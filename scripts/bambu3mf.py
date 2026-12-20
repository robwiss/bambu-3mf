#!/usr/bin/env python3
"""bambu3mf: inspect, extract, build and verify Bambu Studio project 3MFs. Python 3.8+, stdlib only.

  bambu3mf.py inspect  PROJECT.3mf [--json]
  bambu3mf.py extract  PROJECT.3mf OUT_DIR [--frame plate|source] [--plate N] [--include-modifiers]
  bambu3mf.py build    SPEC.json
  bambu3mf.py verify   PROJECT.3mf
  bambu3mf.py selftest PROJECT.3mf... [--keep DIR] [--record]
  bambu3mf.py match-colours '#RRGGBB'... [--lines 'PLA Basic,PLA Matte'] [--template PROJECT.3mf] [--top N]
  bambu3mf.py update-catalog [--source DIR] [--ref REF] [--write] [--accept-format]
  bambu3mf.py fetch-corpus DIR [--count N] [--min-version V | --any-version] [--since DATE] [--firefox [PROFILE]] [--dry-run]

`build` never writes a project from scratch: it copies a 3MF that Bambu Studio itself saved (the template:
printer, filament and process profiles, plate settings, thumbnails) and replaces only the geometry,
the per-object/per-part settings and the project settings named in the spec. See ../SKILL.md.
"""
import argparse
import copy
import heapq
import itertools
import json
import math
import os
import re
import struct
from array import array
import sys
import uuid
import xml.etree.ElementTree as ET
import xml.parsers.expat
import zipfile
from xml.sax.saxutils import escape, quoteattr

NS = {"m": "http://schemas.microsoft.com/3dmanufacturing/core/2015/02",
      "p": "http://schemas.microsoft.com/3dmanufacturing/production/2015/06"}
P_ATTR = "{%s}" % NS["p"]
M_TAG = "{%s}" % NS["m"]
MODEL_HEADER = ('<model unit="millimeter" xml:lang="en-US" xmlns="http://schemas.microsoft.com/3dmanufacturing/core/2015/02" '
                'xmlns:BambuStudio="http://schemas.bambulab.com/package/2021" '
                'xmlns:p="http://schemas.microsoft.com/3dmanufacturing/production/2015/06" requiredextensions="p">')
REL_3DMODEL = "http://schemas.microsoft.com/3dmanufacturing/2013/01/3dmodel"
IDENTITY = "1 0 0 0 1 0 0 0 1 0 0 0"
IDENTITY4 = "1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1"
# Package files by how `build` treats them (names from bbs_3mf.cpp).
REGENERATED = ("3D/3dmodel.model", "3D/_rels/", "3D/Objects/", "Metadata/model_settings.config",
               "Metadata/project_settings.config", "Metadata/filament_sequence.json")
BRIM_FILE = "Metadata/brim_ear_points.txt"
PROFILE_FILE = "Metadata/layer_heights_profile.txt"
RANGES_FILE = "Metadata/layer_config_ranges.xml"
CUT_FILE = "Metadata/cut_information.xml"
GCODE_FILE = "Metadata/custom_gcode_per_layer.xml"
# keyed by object number or plate: rewritten for linked objects/plates, never copied blindly
BOUND_FILES = {BRIM_FILE: "brim ears", PROFILE_FILE: "variable layer height", RANGES_FILE: "height-range modifiers",
               CUT_FILE: "cut data", GCODE_FILE: "colour changes / pauses per layer"}
ASSEMBLY_FILES = ("Metadata/assembly_tree.json", "Metadata/assembly_step.json", "Metadata/assembly_model.json")
COPY_FILES = ("[Content_Types].xml", "_rels/.rels", "Metadata/slice_info.config", "Metadata/bbl_thumbnail.png")
COPY_PREFIXES = ("Auxiliaries/", "Metadata/print_setting_", "Metadata/process_settings_", "Metadata/filament_settings_",
                 "Metadata/machine_settings_")
SLICE_RESULT = re.compile(r"(.*\.gcode(\.md5)?|Metadata/plate_\d+\.json|Metadata/_rels/model_settings\.config\.rels|"
                          r"Metadata/print_profile\.config)$")
KNOWN_MS_TAGS = {"config": {"object", "plate", "assemble"}, "object": {"metadata", "part"},
                 "part": {"metadata", "mesh_stat", "text_info", "BambuStudioShape"},
                 "plate": {"metadata", "model_instance"}}
# Part elements holding parameters of Bambu's text / SVG emboss tools, relative to the part's own transform: carried
# only with the part's unchanged mesh and transform (loss token in the value).
GEOM_PART_TAGS = {"text_info": "text", "BambuStudioShape": "svg_shape"}
# Embossed SVG sources live in the package as 3D/*.svg (bbs_3mf.cpp: MODEL_FOLDER + ".svg"), named by the
# BambuStudioShape filepath3mf attribute.
SHAPE_SVG = re.compile(r"3D/.*\.svg$", re.I)
# Part metadata that describes the part rather than setting a slicer option (bbs_3mf.cpp *_KEY constants).
PART_META_KEYS = ("name", "matrix", "source_file", "source_object_id", "source_volume_id", "source_offset_x",
                  "source_offset_y", "source_offset_z", "source_in_inches", "source_in_meters", "mesh_shared",
                  "extruder")
EPS = 1e-6
BED_TOL = 1e-3  # mm; Bambu-saved objects may touch the bed edge within float precision
# Plate-grid constants (MAX_PLATE_COUNT, LOGICAL_PART_PLATE_GAP), the plate keys Bambu's loader reads, the tested
# Bambu Studio versions and fingerprints of the Bambu source each format rule here relies on live in
# bambu_format.json, maintained by `update-catalog` and `selftest --record`.
PLATE_THUMB = re.compile(r"Metadata/(?:plate_no_light_|plate_|top_|pick_)(\d+)(?:_small)?\.png$")
# Plate metadata keys Bambu's 3MF loader reads (bbs_3mf.cpp) and the spec may set.
PLATE_KEYS = {"name": "plater_name", "locked": "locked", "bed_type": "bed_type", "print_sequence": "print_sequence",
              "spiral_mode": "spiral_mode", "filament_map_mode": "filament_map_mode", "filament_maps": "filament_maps"}


class Fail(Exception):
    pass


DATA_DIR = os.path.dirname(os.path.abspath(__file__))
OPTIONS_PATH = os.path.join(DATA_DIR, "bambu_options.json")
FORMAT_PATH = os.path.join(DATA_DIR, "bambu_format.json")
COLOURS_PATH = os.path.join(DATA_DIR, "bambu_filament_colours.json")


def load_json(path):
    with open(path) as f:
        return json.load(f)


def save_json(path, data):
    tmp = path + ".tmp-write"
    with open(tmp, "w") as f:
        json.dump(data, f, indent=1, sort_keys=True)
        f.write("\n")
    os.replace(tmp, path)


OPTIONS = load_json(OPTIONS_PATH)["options"]
_FORMAT = None


def fmt():
    global _FORMAT
    if _FORMAT is None:
        if not os.path.exists(FORMAT_PATH):
            raise Fail("missing %s; run `bambu3mf.py update-catalog --write --accept-format`" % FORMAT_PATH)
        _FORMAT = load_json(FORMAT_PATH)
    return _FORMAT


def max_plates():
    return int(fmt()["constants"]["max_plates"])


def plate_gap():
    return float(fmt()["constants"]["plate_gap"])


def parse_version(s):
    m = re.search(r"(\d+)\.(\d+)\.(\d+)\.(\d+)", s or "")
    return tuple(int(x) for x in m.groups()) if m else None


def version_str(v):
    return "%02d.%02d.%02d.%02d" % v if v else "unknown"


def newest_tested():
    vs = [parse_version(s) for s in fmt().get("tested_versions", [])]
    vs = [v for v in vs if v]
    return max(vs) if vs else None


def version_warning(v, what):
    top = newest_tested()
    if v and top and v > top:
        return ("%s was saved by Bambu Studio %s, newer than the newest tested %s: run `bambu3mf.py selftest` on "
                "projects saved by this version before trusting the output (`bambu3mf.py fetch-corpus DIR` downloads "
                "MakerWorld projects saved by it)" % (what, version_str(v), version_str(top)))
    return None


def project_version(proj):
    """Bambu Studio version that saved a project: 3dmodel.model 'Application', else slice_info's client version."""
    app = {m.get("name"): (m.text or "") for m in proj.model.findall("m:metadata", NS)}.get("Application", "")
    v = parse_version(app)
    if v is None and "Metadata/slice_info.config" in proj.names:
        for h in ET.fromstring(proj.zip.read("Metadata/slice_info.config")).iter("header_item"):
            if h.get("key") == "X-BBL-Client-Version":
                v = parse_version(h.get("value"))
    return v


# ---------------------------------------------------------------- meshes
# Per-triangle data Bambu stores on <triangle> (bbs_3mf.cpp); STL has no place for any of it.
TRIANGLE_DATA_NAMES = {"paint_color": "colour (multi-material) painting", "paint_supports": "support painting",
                       "paint_seam": "seam painting", "paint_fuzzy_skin": "fuzzy-skin painting",
                       "face_property": "Bambu face hints (small overhang/small hole/exterior appearance, stl.h "
                                        "EnumFaceTypes)",
                       "pid": "3MF colour/material assignment"}
TRIANGLE_CORE_ATTRS = {"v1", "v2", "v3", "p1", "p2", "p3"}  # p1..p3 accompany pid
TRIANGLE_HINT_ATTRS = {"face_property"}  # Bambu-generated hints, not user painting: a note, not a warning


def triangle_data_text(data):
    """{'paint_color': 72088} -> 'colour (multi-material) painting on 72,088 triangles'."""
    return ", ".join("%s on %s triangles" % (TRIANGLE_DATA_NAMES.get(k, k), "{:,}".format(n))
                     for k, n in sorted(data.items()))


def split_triangle_data(data):
    """-> (user painting / colour data, Bambu-generated hints)."""
    return ({k: n for k, n in data.items() if k not in TRIANGLE_HINT_ATTRS},
            {k: n for k, n in data.items() if k in TRIANGLE_HINT_ATTRS})


class Mesh:
    """Triangle mesh in flat arrays (a list of tuples costs ~6x the memory on large MakerWorld projects)."""

    def __init__(self, vertices, faces, tri_data=None, tri_attrs=None):
        if not isinstance(vertices, array):
            vertices = array("d", [c for p in vertices for c in p])
        if not isinstance(faces, array):
            faces = array("i", [i for t in faces for i in t])
        self.v = vertices  # x0 y0 z0 x1 y1 z1 ...
        self.f = faces     # a0 b0 c0 a1 b1 c1 ... (vertex indices)
        self.tri_data = tri_data or {}  # per-triangle attribute -> number of triangles carrying it
        self.tri_attrs = tri_attrs      # None, or one {attribute: value} dict per face (painting etc.)
        self.soup = None   # STL input only: every triangle's corner coordinates in file order, before welding

    @property
    def nf(self):
        return len(self.f) // 3

    def triangles(self):
        f = self.f
        return zip(f[0::3], f[1::3], f[2::3])

    def point(self, i):
        return self.v[3 * i], self.v[3 * i + 1], self.v[3 * i + 2]

    def bounds(self):
        v = self.v
        return (min(v[0::3]), min(v[1::3]), min(v[2::3])), (max(v[0::3]), max(v[1::3]), max(v[2::3]))

    def moved(self, dx, dy, dz):
        return self.transformed((1, 0, 0, 0, 1, 0, 0, 0, 1, dx, dy, dz))

    def transformed(self, t):
        """t: 12 numbers in 3MF order (point' = [x y z 1] * M)."""
        v = self.v
        xs, ys, zs = v[0::3], v[1::3], v[2::3]
        out = array("d", bytes(8 * len(v)))
        for k in range(3):
            a, b, c, d = t[k], t[3 + k], t[6 + k], t[9 + k]
            out[k::3] = array("d", [x * a + y * b + z * c + d for x, y, z in zip(xs, ys, zs)])
        return Mesh(out, self.f, self.tri_data, self.tri_attrs)

    def volume(self):
        vol, v = 0.0, self.v
        for a, b, c in self.triangles():
            a, b, c = 3 * a, 3 * b, 3 * c
            x1, y1, z1, x2, y2, z2, x3, y3, z3 = v[a], v[a + 1], v[a + 2], v[b], v[b + 1], v[b + 2], v[c], v[c + 1], v[c + 2]
            vol += x1 * (y2 * z3 - z2 * y3) - y1 * (x2 * z3 - z2 * x3) + z1 * (x2 * y3 - y2 * x3)
        return vol / 6.0

    def problems(self):
        """Closed, consistently oriented, positive-volume triangle mesh -> []."""
        out = []
        if not self.f:
            return ["no triangles"]
        n = len(self.v) // 3 + 1
        directed = {}  # edge a->b as a*n+b
        for a, b, c in self.triangles():
            if a == b or b == c or a == c:
                out.append("degenerate triangle")
                break
            for e in (a * n + b, b * n + c, c * n + a):
                directed[e] = directed.get(e, 0) + 1
        if any(k > 1 for k in directed.values()):
            out.append("edge used twice in the same direction (flipped faces or non-manifold)")
        if any((e % n) * n + e // n not in directed for e in directed):
            out.append("open edges (mesh not closed)")
        if not out and self.volume() <= 0:
            out.append("non-positive volume (inside-out)")
        return out


def read_stl(path):
    with open(path, "rb") as fh:
        data = fh.read()
    soup = array("d")  # 9 coordinates per triangle, in file order
    if len(data) >= 84 and 84 + 50 * struct.unpack_from("<I", data, 80)[0] == len(data):
        for rec in struct.iter_unpack("<12fH", data[84:]):
            soup.extend(rec[3:12])
    else:
        for line in data.decode("utf-8", "replace").splitlines():
            parts = line.split()
            if parts and parts[0] == "vertex":
                soup.extend(float(x) for x in parts[1:4])
        del soup[len(soup) - len(soup) % 9:]
    if not soup:
        raise Fail("%s: no triangles read" % path)
    index, verts, faces, kept = {}, array("d"), array("i"), array("i")
    for i in range(0, len(soup), 9):
        ids = []
        for j in (i, i + 3, i + 6):
            key = (round(soup[j], 6), round(soup[j + 1], 6), round(soup[j + 2], 6))
            if key not in index:
                index[key] = len(index)
                verts.extend(key)
            ids.append(index[key])
        if len(set(ids)) == 3:
            faces.extend(ids)
            kept.append(i // 9)
    mesh = Mesh(verts, faces)
    mesh.soup = soup
    mesh.kept = kept  # STL triangle number of every face (degenerate triangles are dropped)
    return mesh


def paint_code(filament):
    """Bambu TriangleSelector serialization of one unsplit triangle painted with `filament` (1-based):
    2-bit state after the 2 split bits; states >= 3 escape with 0b11 plus nibbles; nibbles are written reversed."""
    if filament < 3:
        return "%X" % (filament << 2)
    nibbles, rest = [0b1100], filament - 3
    while rest >= 15:
        nibbles.append(15)
        rest -= 15
    nibbles.append(rest)
    return "".join("%X" % n for n in reversed(nibbles))


def paint_states(code):
    """paint_code's inverse for any TriangleSelector string, split triangles included: {state: leaf count}.  Nibbles
    are read from the string's end; 2 split bits (n split sides -> n+1 children, depth first), else a 2-bit state where
    0b11 escapes to 3 + 15 per following 0xF nibble + the next nibble.  State 0 = unpainted, N = filament N."""
    nib = [int(c, 16) for c in reversed(code)]
    i, pending, out = 0, 1, {}
    while pending and i < len(nib):
        c = nib[i]
        i += 1
        pending -= 1
        if c & 0b11:
            pending += (c & 0b11) + 1
            continue
        state = c >> 2
        if state == 3:
            while i < len(nib) and nib[i] == 15:
                state += 15
                i += 1
            state += nib[i] if i < len(nib) else 0
            i += 1
        out[state] = out.get(state, 0) + 1
    return out


def paint_filaments(mesh):
    """{filament: triangles painted with it (wholly or in part)} and the number of unpainted triangles, from the
    mesh's colour painting; None when it has none."""
    if not mesh.tri_attrs or not mesh.tri_data.get("paint_color"):
        return None
    cache, counts, bare = {}, {}, 0
    for a in mesh.tri_attrs:
        code = a.get("paint_color") if a else None
        if not code:
            bare += 1
            continue
        if code not in cache:
            cache[code] = paint_states(code)
        for s in cache[code]:
            if s:
                counts[s] = counts.get(s, 0) + 1
            else:
                bare += 1
    return {"filaments": {str(k): counts[k] for k in sorted(counts)}, "unpainted": bare}


def read_paint(path, mesh, n_filaments, label):
    """Per-triangle filament numbers (whitespace-separated, one per STL triangle in file order, 0 = unpainted)
    -> tri_attrs for `mesh` (read by read_stl)."""
    with open(path) as fh:
        values = fh.read().split()
    n_tri = len(mesh.soup) // 9
    if len(values) != n_tri:
        raise Fail("%s: paint file %s has %d values, the STL has %d triangles" % (label, path, len(values), n_tri))
    try:
        values = [int(v) for v in values]
    except ValueError:
        raise Fail("%s: paint file %s must hold integers (filament numbers, 0 = unpainted)" % (label, path))
    bad = sorted({v for v in values if not 0 <= v <= n_filaments})
    if bad:
        raise Fail("%s: paint file %s uses filament(s) %s; the template has 1..%d" % (label, path, bad, n_filaments))
    codes = {}
    attrs = []
    for t in mesh.kept:
        v = values[t]
        if v:
            if v not in codes:
                codes[v] = {"paint_color": paint_code(v)}
            attrs.append(codes[v])
        else:
            attrs.append(_NO_ATTRS)
    painted = sum(1 for a in attrs if a)
    mesh.tri_attrs = attrs if painted else None
    mesh.tri_data = {"paint_color": painted} if painted else {}
    return mesh


def write_stl(path, mesh):
    out = bytearray(b"bambu3mf".ljust(80, b" "))
    out += struct.pack("<I", mesh.nf)
    for a, b, c in mesh.triangles():
        p1, p2, p3 = mesh.point(a), mesh.point(b), mesh.point(c)
        ux, uy, uz = p2[0] - p1[0], p2[1] - p1[1], p2[2] - p1[2]
        wx, wy, wz = p3[0] - p1[0], p3[1] - p1[1], p3[2] - p1[2]
        n = (uy * wz - uz * wy, uz * wx - ux * wz, ux * wy - uy * wx)
        ln = math.sqrt(sum(c * c for c in n)) or 1.0
        out += struct.pack("<12fH", *(c / ln for c in n), *p1, *p2, *p3, 0)
    tmp = path + ".tmp-write"
    with open(tmp, "wb") as fh:
        fh.write(out)
    os.replace(tmp, path)


def box_mesh(lo, hi):
    (x0, y0, z0), (x1, y1, z1) = lo, hi
    v = [(x0, y0, z0), (x1, y0, z0), (x1, y1, z0), (x0, y1, z0),
         (x0, y0, z1), (x1, y0, z1), (x1, y1, z1), (x0, y1, z1)]
    f = [(0, 2, 1), (0, 3, 2), (4, 5, 6), (4, 6, 7), (0, 1, 5), (0, 5, 4),
         (1, 2, 6), (1, 6, 5), (2, 3, 7), (2, 7, 6), (3, 0, 4), (3, 4, 7)]
    return Mesh(v, f)


def num(v):
    s = ("%.6f" % v).rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


def mesh_object_xml(oid, mesh, chunk=20000):
    """The <object> element for one part, yielded in chunks of lines (large meshes are never one string)."""
    yield '  <object id="%d" p:UUID="%s" type="model">\n   <mesh>\n    <vertices>\n' % (oid, uuid.uuid4())
    v = mesh.v
    for s in range(0, len(v), 3 * chunk):
        yield "".join('     <vertex x="%s" y="%s" z="%s"/>\n' % (num(v[i]), num(v[i + 1]), num(v[i + 2]))
                      for i in range(s, min(s + 3 * chunk, len(v)), 3))
    yield "    </vertices>\n    <triangles>\n"
    attrs = mesh.tri_attrs
    tris = enumerate(mesh.triangles())
    while True:
        lines = []
        for _, (i, (a, b, c)) in zip(range(chunk), tris):
            extra = "".join(" %s=%s" % (k, quoteattr(val)) for k, val in attrs[i].items()) if attrs else ""
            lines.append('     <triangle v1="%d" v2="%d" v3="%d"%s/>\n' % (a, b, c, extra))
        if not lines:
            break
        yield "".join(lines)
    yield "    </triangles>\n   </mesh>\n  </object>\n"


# 3MF mesh objects are read straight from the bytes: an ElementTree of a large model costs ~1 KB per vertex.
_OBJECT_RE = re.compile(rb"<object\b([^>]*)>")
_ID_RE = re.compile(rb'\bid="([^"]*)"')
_VERTEX_RE = re.compile(rb'<vertex\s+x="([^"]*)"\s+y="([^"]*)"\s+z="([^"]*)"\s*/>')
_TRIANGLE_RE = re.compile(rb'<triangle\s+v1="(\d+)"\s+v2="(\d+)"\s+v3="(\d+)"([^>]*?)/>')
_ATTR_RE = re.compile(rb'([\w:]+)="([^"]*)"')
_NO_ATTRS = {}  # shared by every triangle without extra attributes; never mutated


def parse_meshes(data):
    """{object id: Mesh} for every mesh object in a model file. Raises ValueError when the layout is not the plain
    one Bambu writes (prefixes, other attribute order), so the caller can fall back to ElementTree."""
    out = {}
    for m in _OBJECT_RE.finditer(data):
        start = m.end()
        end = data.find(b"</object>", start)
        mesh_at = data.find(b"<mesh", start, end)
        if mesh_at < 0:
            continue
        body = data[mesh_at:end]
        verts = _VERTEX_RE.findall(body)
        tris = _TRIANGLE_RE.findall(body)
        if len(verts) != body.count(b"<vertex") or len(tris) != body.count(b"<triangle"):
            raise ValueError("unusual mesh layout")
        v = array("d", [float(c) for p in verts for c in p])
        f, counts, attrs = array("i"), {}, None
        for i, (a, b, c, rest) in enumerate(tris):
            f.extend((int(a), int(b), int(c)))
            extra = None
            if rest.strip():
                extra = {k.decode(): val.decode() for k, val in _ATTR_RE.findall(rest)
                         if val and k.decode() not in TRIANGLE_CORE_ATTRS}
            if extra:
                if attrs is None:
                    attrs = [_NO_ATTRS] * i
                attrs.append(extra)
                for k in extra:
                    counts[k] = counts.get(k, 0) + 1
            elif attrs is not None:
                attrs.append(_NO_ATTRS)
        out[_ID_RE.search(m.group(1)).group(1).decode()] = Mesh(v, f, counts, attrs)
    return out


def parse_meshes_et(root):
    out = {}
    for obj in root.iter(M_TAG + "object"):
        mesh = obj.find("m:mesh", NS)
        if mesh is None:
            continue
        v = array("d", [float(e.get(k)) for e in mesh.iter(M_TAG + "vertex") for k in "xyz"])
        f, counts, attrs = array("i"), {}, []
        for e in mesh.iter(M_TAG + "triangle"):
            f.extend((int(e.get("v1")), int(e.get("v2")), int(e.get("v3"))))
            extra = {k: val for k, val in e.attrib.items() if k not in TRIANGLE_CORE_ATTRS and val}
            attrs.append(extra or _NO_ATTRS)
            for k in extra:
                counts[k] = counts.get(k, 0) + 1
        out[obj.get("id")] = Mesh(v, f, counts, attrs if counts else None)
    return out


def compose(a, b):
    """3MF transforms (row vectors): applying a, then b."""
    rows = [a[0:3], a[3:6], a[6:9]]
    out = []
    for r in rows:
        out += [r[0] * b[j] + r[1] * b[3 + j] + r[2] * b[6 + j] for j in range(3)]
    out += [a[9] * b[j] + a[10] * b[3 + j] + a[11] * b[6 + j] + b[9 + j] for j in range(3)]
    return out


def invert(t):
    """Inverse of an invertible 3MF affine transform (12 numbers, row vectors)."""
    a, b, c, d, e, f, g, h, i = t[0:9]
    det = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
    m = [(e * i - f * h) / det, (c * h - b * i) / det, (b * f - c * e) / det,
         (f * g - d * i) / det, (a * i - c * g) / det, (c * d - a * f) / det,
         (d * h - e * g) / det, (b * g - a * h) / det, (a * e - b * d) / det]
    x, y, z = t[9:12]
    return m + [-(x * m[j] + y * m[3 + j] + z * m[6 + j]) for j in range(3)]


_PROJECTS = []  # [(file identity, Project)], newest last


def open_project(path):
    """Project, shared while the file is unchanged (identity survives build's atomic rename)."""
    st = os.stat(path)
    key = (st.st_dev, st.st_ino, st.st_mtime_ns, st.st_size)
    for k, p in _PROJECTS:
        if k == key:
            return p
    p = Project(path)
    _PROJECTS.append((key, p))
    del _PROJECTS[:-2]
    return p


# ---------------------------------------------------------------- reading a project
class Project:
    def __init__(self, path):
        self.path = path
        self.zip = zipfile.ZipFile(path)
        self.names = set(self.zip.namelist())
        self.settings = json.loads(self.zip.read("Metadata/project_settings.config")) \
            if "Metadata/project_settings.config" in self.names else {}
        self.model = ET.fromstring(self.zip.read("3D/3dmodel.model"))
        self.model_settings = ET.fromstring(self.zip.read("Metadata/model_settings.config")) \
            if "Metadata/model_settings.config" in self.names else None
        self._meshes = {}  # model file -> {object id: Mesh}
        self._objects = None

    def object_mesh(self, path, oid):
        path = path.lstrip("/")
        if path not in self._meshes:
            data = self.zip.read(path)
            try:
                self._meshes[path] = parse_meshes(data)
            except ValueError:
                self._meshes[path] = parse_meshes_et(ET.fromstring(data))
        mesh = self._meshes[path].get(oid)
        if mesh is None:
            raise Fail("%s: no mesh object with id %s" % (path, oid))
        return mesh

    def settings_by_object(self):
        """{object id: (object metadata dict, {part id: (subtype, metadata dict)})} from model_settings.config."""
        out = {}
        if self.model_settings is None:
            return out
        for o in self.model_settings.findall("object"):
            meta = {m.get("key"): m.get("value") for m in o.findall("metadata") if m.get("key")}
            parts = {}
            for p in o.findall("part"):
                pm = {m.get("key"): m.get("value") for m in p.findall("metadata") if m.get("key")}
                parts[p.get("id")] = (p.get("subtype", "normal_part"), pm)
            out[o.get("id")] = (meta, parts)
        return out

    def objects(self):
        """[{id, name, transform, settings, el (model_settings <object> or None), parts=[{id, subtype, name, raw (mesh
        as stored), ct (component transform), mesh (world), settings, el}]}], read once per Project."""
        if self._objects is None:
            self._objects = list(self._read_objects())
        return self._objects

    def _read_objects(self):
        sett = self.settings_by_object()
        ms = {o.get("id"): o for o in self.model_settings.findall("object")} if self.model_settings is not None else {}
        build = self.model.find("m:build", NS)
        ident = [float(x) for x in IDENTITY.split()]
        for item in build.findall("m:item", NS):
            oid = item.get("objectid")
            t = [float(x) for x in (item.get("transform") or IDENTITY).split()]
            obj = self.model.find("m:resources/m:object[@id='%s']" % oid, NS)
            meta, part_meta = sett.get(oid, ({}, {}))
            oel = ms.get(oid)
            pel = {p.get("id"): p for p in oel.findall("part")} if oel is not None else {}
            parts = []
            comps = obj.find("m:components", NS)
            if comps is not None:
                for c in comps.findall("m:component", NS):
                    ct = [float(x) for x in (c.get("transform") or IDENTITY).split()]
                    raw = self.object_mesh(c.get(P_ATTR + "path") or "3D/3dmodel.model", c.get("objectid"))
                    sub, pm = part_meta.get(c.get("objectid"), ("normal_part", {}))
                    parts.append({"id": c.get("objectid"), "subtype": sub, "name": pm.get("name", ""), "raw": raw,
                                  "ct": ct, "mesh": raw.transformed(compose(ct, t)), "settings": pm,
                                  "el": pel.get(c.get("objectid"))})
            else:
                raw = self.object_mesh("3D/3dmodel.model", oid)
                parts.append({"id": oid, "subtype": "normal_part", "name": meta.get("name", ""), "raw": raw,
                              "ct": ident, "mesh": raw.transformed(t), "settings": {}, "el": None})
            yield {"id": oid, "name": meta.get("name", "object %s" % oid), "transform": t,
                   "settings": meta, "parts": parts, "el": oel}

    def plates(self):
        """[{index (1-based), metadata dict, object_ids}] from model_settings.config, in plater_id order."""
        out = []
        if self.model_settings is None:
            return out
        for pl in self.model_settings.findall("plate"):
            meta = {m.get("key"): m.get("value") for m in pl.findall("metadata") if m.get("key")}
            ids = [mi.find("metadata[@key='object_id']").get("value") for mi in pl.findall("model_instance")]
            out.append({"index": int(meta.get("plater_id", len(out) + 1)), "metadata": meta, "object_ids": ids})
        return sorted(out, key=lambda p: p["index"])

    def plate_of(self):
        """{object id: plate index}; objects not listed in any plate map to 1."""
        return {oid: p["index"] for p in self.plates() for oid in p["object_ids"]}

    def object_index(self):
        """{3MF object id: 1-based object number}. Bambu numbers objects by first appearance in the build list
        (instances share one), and keys brim ears, layer profiles/ranges and cut data by that number."""
        out = {}
        for item in self.model.find("m:build", NS).findall("m:item", NS):
            out.setdefault(item.get("objectid"), len(out) + 1)
        return out

    def extras(self):
        """Project data outside meshes and settings: object-bound files (by object number), per-plate colour
        changes, model_settings elements this script does not know, and package files by category."""
        if getattr(self, "_extras", None) is not None:
            return self._extras
        ex = {"brim_ears": {}, "layer_profile": {}, "layer_ranges": {}, "cut": {}, "custom_gcode": {},
              "unknown_object_tags": {}, "unknown_tags": [], "files": {}}
        text = lambda n: self.zip.read(n).decode("utf-8", "replace") if n in self.names else ""
        version = 0
        for line in text(BRIM_FILE).splitlines():
            line = line.strip()
            if line.startswith("brim_points_format_version="):
                version = int(line.split("=")[1])
            elif "|" in line:
                head, _, body = line.partition("|")
                vals = [float(x) for x in body.split()]
                step = 5 if version >= 1 else 4
                ex["brim_ears"][int(head.split("=")[1])] = [
                    vals[i:i + step] + ([-1.0] if step == 4 else []) for i in range(0, len(vals), step)]
        for line in text(PROFILE_FILE).splitlines():
            if "|" in line:
                head, _, body = line.partition("|")
                ex["layer_profile"][int(head.split("=")[1])] = body.strip()
        if RANGES_FILE in self.names:
            for o in ET.fromstring(self.zip.read(RANGES_FILE)).iter("object"):
                ex["layer_ranges"][int(o.get("id"))] = o
        if CUT_FILE in self.names:
            for o in ET.fromstring(self.zip.read(CUT_FILE)).iter("object"):
                cid = o.find("cut_id")
                if (cid is not None and cid.get("id", "0") != "0") or o.find("connectors") is not None:
                    ex["cut"][int(o.get("id"))] = o
        if GCODE_FILE in self.names:
            for pl in ET.fromstring(self.zip.read(GCODE_FILE)).iter("plate"):
                info = pl.find("plate_info")
                if info is not None and pl.find("layer") is not None:
                    ex["custom_gcode"][int(info.get("id"))] = pl
        if self.model_settings is not None:
            ms = self.model_settings
            ex["unknown_tags"] = sorted({c.tag for c in ms if c.tag not in KNOWN_MS_TAGS["config"]} |
                                        {"plate/" + c.tag for p in ms.findall("plate") for c in p
                                         if c.tag not in KNOWN_MS_TAGS["plate"]})
            for o in ms.findall("object"):
                tags = {c.tag for c in o if c.tag not in KNOWN_MS_TAGS["object"]}
                tags |= {"part/" + c.tag for p in o.findall("part") for c in p if c.tag not in KNOWN_MS_TAGS["part"]}
                if tags:
                    ex["unknown_object_tags"][o.get("id")] = sorted(tags)
        for n in self.names:
            ex["files"][n] = classify_file(n)
        self._extras = ex
        return ex


def classify_file(name):
    """copy | regenerated | bound | shape_svg | slice | assembly | unknown (see build's file policy)."""
    if name.endswith("/"):
        return "copy"
    if name in BOUND_FILES:
        return "bound"
    if SHAPE_SVG.match(name):
        return "shape_svg"
    if name.startswith(REGENERATED):
        return "regenerated"
    if SLICE_RESULT.match(name):
        return "slice"
    if name in ASSEMBLY_FILES:
        return "assembly"
    if name in COPY_FILES or name.startswith(COPY_PREFIXES) or PLATE_THUMB.match(name):
        return "copy"
    return "unknown"


def object_settings_only(meta):
    return {k: v for k, v in meta.items() if k not in ("name", "extruder", "module")}


def part_settings_only(meta):
    return {k: v for k, v in meta.items() if k not in PART_META_KEYS}


# ---------------------------------------------------------------- settings handling
def format_value(key, value, template_value):
    """Spec value -> Bambu serialization; lists broadcast to the template's vector length."""
    def scalar(v):
        if isinstance(v, bool):
            return "1" if v else "0"
        if isinstance(v, float):
            return num(v)
        return str(v)
    if isinstance(template_value, list):
        n = len(template_value)
        if isinstance(value, list):
            if len(value) != n:
                raise Fail("%s: template has %d values, spec gives %d" % (key, n, len(value)))
            return [scalar(v) for v in value]
        return [scalar(value)] * n
    if isinstance(value, list):
        raise Fail("%s is a single value in the template, spec gives a list" % key)
    return scalar(value)


def check_key(key, value, template, scope, warns):
    """scope: 'project' | 'object'. value already serialized (str or list of str)."""
    if key not in template:
        raise Fail("%s: unknown setting (not in the template's project_settings.config); check the spelling" % key)
    if key not in OPTIONS:
        # In the template (so this Bambu Studio has it) but newer than the catalog: allow, flag it.
        warns.append("%s is not in the setting catalog (newer Bambu Studio?); written unchecked. "
                     "Run `bambu3mf.py update-catalog`." % key)
        return
    opt = OPTIONS[key]
    group = opt.get("group")
    if scope == "object" and group != "print":
        raise Fail("%s is a %s setting; only process (print) settings can be set per object or modifier%s"
                   % (key, group or "non-preset",
                      " - put it in spec.project_settings" if group == "filament" else ""))
    if scope == "project" and group not in ("print", "filament"):
        raise Fail("%s is a %s setting (printer, nozzle, bed or AMS mapping); choose it in Bambu Studio and "
                   "re-save the template instead" % (key, group or "non-preset"))
    if "enum" in opt:
        for v in (value if isinstance(value, list) else [value]):
            if v not in opt["enum"]:
                raise Fail("%s=%r is not one of %s (if Bambu Studio added it, run `bambu3mf.py update-catalog`)"
                           % (key, v, opt["enum"]))


def serialize_object_setting(key, value, template, warns):
    """Per-object/per-part metadata value; vectors are comma-joined (ConfigOption::serialize)."""
    v = format_value(key, value, template.get(key))
    check_key(key, v, template, "object", warns)
    return ",".join(v) if isinstance(v, list) else v


def bed_bounds(settings):
    pts = settings.get("printable_area")
    if not pts:
        return None
    xy = [tuple(float(c) for c in p.split("x")) for p in pts]
    xs, ys = zip(*xy)
    return min(xs), min(ys), max(xs), max(ys)


def brim_margin(obj_settings, project):
    btype = obj_settings.get("brim_type", project.get("brim_type", "auto_brim"))
    if btype == "no_brim":
        return 0.0
    return float(obj_settings.get("brim_width", project.get("brim_width", 5)))


def plate_columns(count):
    """PartPlate.hpp compute_colum_count(): ceil-ish sqrt layout of the plate grid."""
    v = math.sqrt(count)
    r = math.floor(v + 0.5)
    return r + 1 if v > r else r


def plate_origin(index, count, settings):
    """World XY origin of plate `index` (1-based) in a project with `count` plates. Bambu sizes plates from the
    printable_area bounding box (Plater: printable bbox grown by the axes tip radius, minus the same radius,
    truncated to int by PartPlateList::reset_size)."""
    b = bed_bounds(settings)
    w, d = int(b[2] - b[0] + EPS), int(b[3] - b[1] + EPS)
    cols = plate_columns(count)
    i = index - 1
    return (i % cols) * w * (1 + plate_gap()), -(i // cols) * d * (1 + plate_gap())


def layer_index_at(z, project, label):
    """1-based index of the uniform layer whose top is at z (first layer initial_layer_print_height, the rest
    layer_height). Fails when z is not a layer top, listing the nearest ones."""
    sp = slicing_params(project, {}, 0)
    first, lh = sp["first"], sp["layer_height"]
    if not isinstance(z, (int, float)) or z < first - 1e-3:
        raise Fail("%s: z %r must be a layer top at or above the first layer (%g mm)" % (label, z, first))
    k = round((z - first) / lh)
    top = first + k * lh
    if abs(top - z) > 1e-3:
        lo = first + math.floor((z - first) / lh) * lh
        raise Fail("%s: z %g mm is not a layer top (first layer %g mm, then %g mm layers); nearest: %.4g or %.4g"
                   % (label, z, first, lh, lo, lo + lh))
    return k + 1, top, first + (k + 1) * lh


def plate_layer_controls(spec_plate, project, label):
    """Plate 'pauses' and 'filament_order' -> (model_settings plate metadata, [pause top_z], notes).
    pauses: z of the last layer before each pause; Bambu pauses before printing the next layer, whose top_z is
    what custom_gcode_per_layer.xml stores. filament_order: [{"layers": [a, b] | "until_z": z, "order": [...]}]
    -> Bambu's 'Other layers filament sequence' (Customize): layer ranges (1-based, from 2) with every filament
    once; listed filaments print first, in that order, the rest follow in slot order."""
    meta, tops, notes = {}, [], []
    n_fil = len(project.get("filament_settings_id", []))
    pauses = spec_plate.get("pauses", [])
    if not isinstance(pauses, list):
        raise Fail("%s: pauses must be a list of z heights (mm)" % label)
    for z in pauses:
        k, top, nxt = layer_index_at(z, project, label + " pause")
        tops.append(round(nxt, 6))
        notes.append("%s: pause after layer %d (z %.2f mm), before layer %d (top z %.2f mm)" % (label, k, top, k + 1, nxt))
    ranges = spec_plate.get("filament_order", [])
    if not isinstance(ranges, list):
        raise Fail("%s: filament_order must be a list of {layers|until_z, order}" % label)
    seq = []
    for r in ranges:
        if not isinstance(r, dict) or "order" not in r or ("layers" in r) == ("until_z" in r):
            raise Fail("%s: each filament_order entry needs 'order' and one of 'layers': [from, to] or 'until_z'" % label)
        if "layers" in r:
            a, b = r["layers"] if isinstance(r["layers"], list) and len(r["layers"]) == 2 else (None, None)
        else:
            a, b = 2, layer_index_at(r["until_z"], project, label + " filament_order")[0]
        if not (isinstance(a, int) and isinstance(b, int) and 2 <= a <= b):
            raise Fail("%s: filament_order layers must be [from, to] with 2 <= from <= to (layer 1 is the first "
                       "layer, which Bambu orders separately)" % label)
        order = r["order"]
        if (not isinstance(order, list) or not all(isinstance(f, int) and 1 <= f <= n_fil for f in order)
                or len(set(order)) != len(order)):
            raise Fail("%s: filament_order order must list distinct filaments 1..%d" % (label, n_fil))
        full = order + [f for f in range(1, n_fil + 1) if f not in order]
        seq += [a, b] + full
        notes.append("%s: layers %d-%d print filaments in the order %s" % (label, a, b, " ".join(map(str, order))))
    if ranges:
        meta["other_layers_print_sequence"] = " ".join(map(str, seq))
        meta["other_layers_print_sequence_nums"] = str(len(ranges))
    return meta, tops, notes


def plate_metadata(spec_plate, project, label):
    """Spec plate dict -> {model_settings key: value}, validated against Bambu's enums."""
    out = {}
    for key, value in spec_plate.items():
        if key not in PLATE_KEYS:
            raise Fail("%s: unknown plate key %r; allowed: %s" % (label, key, sorted(PLATE_KEYS)))
        mkey = PLATE_KEYS[key]
        if key in ("locked", "spiral_mode"):
            if not isinstance(value, bool):
                raise Fail("%s: %s must be true or false" % (label, key))
            out[mkey] = "true" if value else "false"
        elif key == "filament_maps":
            n_fil, n_noz = len(project.get("filament_settings_id", [])), len(project.get("nozzle_diameter", [1]))
            if not isinstance(value, list) or len(value) != n_fil or not all(isinstance(v, int) and 1 <= v <= n_noz for v in value):
                raise Fail("%s: filament_maps needs %d integers (one per filament), each 1..%d (nozzle)" % (label, n_fil, n_noz))
            out[mkey] = " ".join(str(v) for v in value)
        elif key == "name":
            out[mkey] = str(value)
        else:
            enum = OPTIONS.get({"bed_type": "curr_bed_type"}.get(key, key), {}).get("enum")
            if enum and value not in enum:
                raise Fail("%s: %s=%r is not one of %s" % (label, key, value, enum))
            out[mkey] = str(value)
    return out


# ---------------------------------------------------------------- carry-over (template objects -> output)
GEOM_TOL = 1e-3  # mm; STL coordinates are float32
NO_CARRY_ATTRS = {"pid"}  # references 3MF material resources that build does not write
CARRY_LABELS = {"painting": "colour/support/seam/fuzzy-skin painting", "brim_ears": "brim ears",
                "layer_profile": "variable layer height", "layer_ranges": "height-range modifiers",
                "cut_info": "cut data (cut connectors / cut group)",
                "material_assignment": "3MF colour/material assignment",
                "text": "editable text (the shape stays, but Bambu can no longer edit it as text)",
                "svg_shape": "editable SVG emboss (the shape stays, but Bambu can no longer edit it as SVG)"}


def class_rank(parts):
    """(class, rank) per part: class 0 = normal parts, 1 = modifiers/negative parts/blockers, rank = order within."""
    seen, out = [0, 0], []
    for p in parts:
        c = 0 if p["subtype"] == "normal_part" else 1
        out.append((c, seen[c]))
        seen[c] += 1
    return out


def corners(mesh):
    """Flat triangle corner coordinates (9 per triangle) in order: the STL's own triangles when read from STL,
    before welding."""
    if mesh.soup is not None:
        return mesh.soup
    v, out = mesh.v, array("d")
    for a, b, c in mesh.triangles():
        out.extend(v[3 * a:3 * a + 3])
        out.extend(v[3 * b:3 * b + 3])
        out.extend(v[3 * c:3 * c + 3])
    return out


def geometry_offset(src_parts, out_parts):
    """Translation d with out = src + d when every template part (paired by class and rank) has the same triangles
    in the same order; None when anything differs (edited, rotated, scaled, re-meshed, parts added/removed).
    Modifiers added after the template's own ones are allowed: they are new volumes, not edits."""
    a = dict(zip(class_rank(src_parts), src_parts))
    b = dict(zip(class_rank(out_parts), out_parts))
    if not set(a) <= set(b) or any(k[0] == 0 for k in set(b) - set(a)) or not any(k[0] == 0 for k in a):
        return None
    lo = lambda parts: [min(p["mesh"].bounds()[0][i] for p in parts) for i in range(3)]
    la = lo([p for k, p in a.items() if k[0] == 0])
    lb = lo([p for k, p in b.items() if k[0] == 0])
    d = tuple(lb[i] - la[i] for i in range(3))
    for k, pa in a.items():
        ta, tb = corners(pa["mesh"]), corners(b[k]["mesh"])
        if len(ta) != len(tb):
            return None
        for axis in range(3):
            da = d[axis]
            if any(abs(y - x - da) > GEOM_TOL for x, y in zip(ta[axis::3], tb[axis::3])):
                return None
    return d


def geom_tags(parts):
    """Loss tokens of text/SVG emboss parameters on these template parts."""
    return sorted({GEOM_PART_TAGS[c.tag] for p in parts if p.get("el") is not None for c in p["el"]
                   if c.tag in GEOM_PART_TAGS})


def relink(src, num, out_parts, spec_obj, ex):
    """Compare template object `src` (object number `num`) with the spec object built from it.
    Returns (losses [(token, description)], carried {...}). When the geometry is unchanged up to a translation,
    carried['reuse'] maps each output part (class, rank) to its template part, whose stored mesh, transform and
    part data build then writes unchanged, and carried['offset'] is that translation."""
    losses, carried = [], {"notes": []}
    spec_settings = spec_obj.get("settings", {})
    for k, v in object_settings_only(src["settings"]).items():
        if k not in spec_settings:
            losses.append(("setting:" + k, "per-object setting %s = %s" % (k, v)))
    if "filament" not in spec_obj and src["settings"].get("extruder", "1") not in ("1", "0"):
        losses.append(("filament", "filament slot %s (the spec has no 'filament', so it would print with 1)"
                       % src["settings"]["extruder"]))
    a = dict(zip(class_rank(src["parts"]), src["parts"]))
    b = dict(zip(class_rank(out_parts), out_parts))
    for key, sp in a.items():
        kind = "part" if key[0] == 0 else sp["subtype"].replace("_part", "")
        op = b.get(key)
        if op is None:
            losses.append(("parts" if key[0] == 0 else "modifiers",
                           "%s %r (%s) and its settings" % (kind, sp["name"], sp["subtype"])))
            continue
        for k, v in part_settings_only(sp["settings"]).items():
            if k not in op["settings"]:
                losses.append(("part_setting:" + k, "%s %r setting %s = %s" % (kind, sp["name"], k, v)))
        if sp["settings"].get("extruder") not in (None, "0") and op["filament"] is None:
            losses.append(("part_filament", "%s %r filament slot %s" % (kind, sp["name"], sp["settings"]["extruder"])))
    for tag in ex["unknown_object_tags"].get(src["id"], []):
        losses.append(("unknown:" + tag, "model_settings <%s> data this script does not understand" % tag))
    if any("pid" in p["mesh"].tri_data for p in src["parts"]):
        losses.append(("material_assignment", CARRY_LABELS["material_assignment"]))
    has = {"painting": any(k not in TRIANGLE_HINT_ATTRS and k not in NO_CARRY_ATTRS
                           for p in src["parts"] for k in p["mesh"].tri_data),
           "brim_ears": num in ex["brim_ears"],
           # a spec 'layer_heights' replaces the template's profile, so it is not lost when the geometry changes
           "layer_profile": num in ex["layer_profile"] and "layer_heights" not in spec_obj,
           "layer_ranges": num in ex["layer_ranges"], "cut_info": num in ex["cut"]}
    for token in geom_tags(src["parts"]):
        has[token] = True
    d = geometry_offset(src["parts"], out_parts)
    if d is None:
        for token, present in has.items():
            if present:
                losses.append((token, "%s: cannot be re-attached because the geometry differs from the template "
                                      "object (edited, rotated, scaled or parts added/removed)" % CARRY_LABELS[token]))
        if any("face_property" in p["mesh"].tri_data for p in src["parts"]):
            carried["notes"].append("Bambu face hints not re-attached (geometry differs)")
        return losses, carried
    n_norm = sum(1 for p in out_parts if p["subtype"] == "normal_part")
    vmap = {i: (r if c == 0 else n_norm + r) for i, (c, r) in enumerate(class_rank(src["parts"]))}
    carried["painted_triangles"] = sum(1 for p in src["parts"] for t in (p["raw"].tri_attrs or [])
                                       if any(k not in TRIANGLE_HINT_ATTRS and k not in NO_CARRY_ATTRS for k in t))
    carried["same_geometry"] = True
    carried["offset"] = d
    carried["reuse"] = a
    carried["editable"] = sum(1 for p in src["parts"] if p.get("el") is not None
                              and any(c.tag in GEOM_PART_TAGS for c in p["el"]))
    # the object keeps its own frame (stored meshes + transforms), so object-frame data carries as is
    if has["brim_ears"]:
        carried["brim"] = [((x, y, z), r, vmap.get(int(vol), -1) if vol >= 0 else -1)
                           for x, y, z, r, vol in ex["brim_ears"][num]]
    if has["layer_profile"]:
        carried["profile"] = ex["layer_profile"][num]
    if has["layer_ranges"]:
        carried["ranges"] = ex["layer_ranges"][num]
    if has["cut_info"]:
        el = copy.deepcopy(ex["cut"][num])
        for c in el.iter("connector"):
            c.set("volume_id", str(vmap.get(int(c.get("volume_id", "-1")), -1)))
        carried["cut"] = el
    return losses, carried


def template_summary(tpl):
    """Human list of what a template project holds beyond geometry and project settings."""
    ex, items = tpl.extras(), []
    painted = project_triangle_data(tpl)
    if painted and painted["paint"]:
        items.append("%s (%d object(s))" % (triangle_data_text(painted["paint"]), painted["paint_objects"]))
    n_set = sum(1 for o in tpl.objects() if object_settings_only(o["settings"]) or
                any(part_settings_only(p["settings"]) for p in o["parts"]))
    if n_set:
        items.append("per-object/part settings on %d object(s)" % n_set)
    n_mod = sum(1 for o in tpl.objects() if any(p["subtype"] != "normal_part" for p in o["parts"]))
    if n_mod:
        items.append("modifier/negative parts on %d object(s)" % n_mod)
    for key, label in (("brim_ears", "brim ears"), ("layer_profile", "variable layer height"),
                       ("layer_ranges", "height-range modifiers"), ("cut", "cut data")):
        if ex[key]:
            items.append("%s on %d object(s)" % (label, len(ex[key])))
    if ex["custom_gcode"]:
        items.append("colour changes / pauses on plate(s) %s" % ", ".join(map(str, sorted(ex["custom_gcode"]))))
    return items


def package_losses(tpl):
    """[(token, description)] for template files/elements build can never carry."""
    ex, out = tpl.extras(), []
    for n, kind in sorted(ex["files"].items()):
        if kind == "assembly":
            out.append(("assembly", "assembly view data (%s)" % n))
        elif kind == "unknown":
            out.append(("file:" + n, "package file %s (unknown to this script)" % n))
    for tag in ex["unknown_tags"]:
        out.append(("model_settings:" + tag, "model_settings <%s> data this script does not understand" % tag))
    return list(dict.fromkeys(out))


def render_bound_files(objects):
    """Object-bound files for carried data, keyed by output object number (spec order)."""
    files = {}
    brim = [(n, o["carried"]["brim"]) for n, o in enumerate(objects, 1) if o["carried"].get("brim")]
    if brim:
        lines = ["brim_points_format_version=1"]
        for n, pts in brim:
            lines.append("object_id=%d|%s" % (n, " ".join("%f %f %f %f %d" % (p[0], p[1], p[2], r, v)
                                                           for p, r, v in pts)))
        files[BRIM_FILE] = "\n".join(lines) + "\n"
    prof = [(n, o["carried"]["profile"]) for n, o in enumerate(objects, 1) if o["carried"].get("profile")]
    if prof:
        files[PROFILE_FILE] = "".join("object_id=%d|%s\n" % (n, v) for n, v in prof)
    for key, path, tag in (("ranges", RANGES_FILE, "objects"), ("cut", CUT_FILE, "objects")):
        found = [(n, o["carried"][key]) for n, o in enumerate(objects, 1) if o["carried"].get(key) is not None]
        if found:
            root = ET.Element(tag)
            for n, el in found:
                el = copy.deepcopy(el)
                el.set("id", str(n))
                root.append(el)
            files[path] = '<?xml version="1.0" encoding="utf-8"?>\n' + ET.tostring(root, encoding="unicode") + "\n"
    return files


# ---------------------------------------------------------------- variable layer height
# Ports of Bambu Studio's layer-height code: SlicingParameters::create_from_config, layer_height_profile_adaptive,
# smooth_height_profile, layer_height_profile_from_ranges, generate_object_layers (Slicing.cpp), SlicingAdaptive.cpp
# and the profile check in PrintObject::update_layer_height_profile. update-catalog fingerprints all of them.
# A profile is [(z, h), ...]: z from the object's bottom (0) to its top, h the layer height there; Bambu interpolates
# linearly between points. It is stored per object as "object_id=N|z;h;z;h;..." in layer_heights_profile.txt.
LAYER_EPS = 1e-4      # libslic3r EPSILON
LAYER_STEP = 0.04     # Slicing.cpp LAYER_HEIGHT_CHANGE_STEP: adaptive changes the height at most this much per layer
PROFILE_Z_TOL = 1e-3  # update_layer_height_profile: the profile's last z must be the object's height within this


def slicing_params(project, obj_settings, height):
    """The SlicingParameters the layer-height editor uses for an object `height` mm tall. obj_settings: its
    per-object settings (serialized strings), which override the project's. Printer min/max layer heights are
    combined over every extruder (Bambu uses the object's extruders; presets give them all the same values)."""
    def num_setting(key, default):
        v = obj_settings.get(key, project.get(key))
        if isinstance(v, list):
            v = v[0] if v else None
        try:
            return float(str(v).split(",")[0])
        except (TypeError, ValueError):
            return default
    lh = num_setting("layer_height", 0.2)
    first = num_setting("initial_layer_print_height", 0.0)
    first = lh if first <= 0 else first
    raft = num_setting("raft_layers", 0.0) > 0
    vec = lambda key: [float(x) if x not in ("", "nil") else 0.0 for x in
                       (project.get(key) if isinstance(project.get(key), list) else [project.get(key, 0)])]
    lo, hi = 0.01, float("inf")
    for mn, mx, nozzle in zip(vec("min_layer_height"), vec("max_layer_height"), vec("nozzle_diameter")):
        mn = 0.07 if mn == 0 else max(0.01, mn)
        lo, hi = max(lo, mn), min(hi, max(mn, 0.75 * nozzle if mx == 0 else mx))
    if hi == float("inf"):
        hi = 0.75 * 0.4
    return {"layer_height": lh, "first": lh if raft else first, "fixed": not raft,
            "min": min(lo, lh), "max": max(hi, lh), "height": height}


def parse_profile(text):
    vals = [float(x) for x in text.split(";")]
    return list(zip(vals[0::2], vals[1::2]))


def format_profile(pairs):
    return ";".join("%f;%f" % p for p in pairs)  # bbs_3mf.cpp writes "%f"


def profile_problems(text, sp):
    """Why Bambu Studio would ignore this profile text (and print uniform layers instead); [] when it uses it."""
    try:
        vals = [float(x) for x in text.split(";")]
    except ValueError:
        return ["not a ';'-separated list of numbers"]
    if len(vals) <= 4 or len(vals) % 2:
        return ["%d values; Bambu's loader needs an even count above 4" % len(vals)]
    pairs = list(zip(vals[0::2], vals[1::2]))
    out = []
    if abs(pairs[-1][0] - sp["height"]) > PROFILE_Z_TOL:
        out.append("it ends at Z=%.4f but the object is %.4f mm tall" % (pairs[-1][0], sp["height"]))
    hs = [h for _, h in pairs]
    if min(hs) < sp["min"] - LAYER_EPS or max(hs) > sp["max"] + LAYER_EPS:
        out.append("layer heights %.3f-%.3f mm are outside the printer's %.3f-%.3f mm"
                   % (min(hs), max(hs), sp["min"], sp["max"]))
    if sp["fixed"] and abs(pairs[0][1] - sp["first"]) > 1e-9:
        out.append("it starts with a %.3f mm layer but the first layer height is %.3f mm" % (pairs[0][1], sp["first"]))
    if any(b[0] < a[0] - LAYER_EPS for a, b in zip(pairs, pairs[1:])):
        out.append("its Z values decrease")
    return out


def profile_layers(pairs, sp):
    """Layer tops Bambu slices from a profile (generate_object_layers; precise_z_height only reshuffles the top 5)."""
    flat = [c for p in pairs for c in p]
    tops, print_z, idx, top = [], 0.0, 0, sp["height"]
    if sp["fixed"]:
        print_z = sp["first"]
        tops.append(print_z)
    slice_z = print_z + 0.5 * sp["min"]
    while slice_z < top:
        height = sp["min"]
        if idx < len(flat):
            nxt = idx + 2
            while nxt < len(flat) and slice_z >= flat[nxt]:
                idx, nxt = nxt, nxt + 2
            height = flat[idx + 1]
            if nxt < len(flat):
                z1, z2 = flat[idx], flat[nxt]
                height += (flat[nxt + 1] - height) * (slice_z - z1) / (z2 - z1)
        slice_z = print_z + 0.5 * height
        if slice_z >= top:
            break
        print_z += height
        slice_z = print_z + 0.5 * sp["min"]
        tops.append(print_z)
    return tops


def ranges_profile(ranges, sp):
    """layer_height_profile_from_ranges: [(z_lo, z_hi, h)] -> profile; Z outside the ranges gets the layer height.
    With no ranges this is the uniform profile Bambu slices when an object has no variable layer height."""
    top, lh = sp["height"], sp["layer_height"]
    spans = [(0.0, sp["first"], sp["first"])] if sp["fixed"] else []
    for lo, hi, h in sorted(ranges):
        hi = min(hi, top)
        if spans:
            lo = max(lo, spans[-1][1])
        if lo + LAYER_EPS < hi:
            spans.append((lo, hi, h))
    prof = []

    def append(z, h):
        if prof and abs(prof[-1][1] - h) < LAYER_EPS:
            if abs(prof[-1][0] - z) < LAYER_EPS:
                return
            if len(prof) >= 2 and abs(prof[-2][1] - h) < LAYER_EPS:
                prof[-1] = (z, prof[-1][1])
                return
        prof.append((z, h))
    for lo, hi, h in spans:
        z = prof[-1][0] if prof else 0.0
        if lo > z + LAYER_EPS:
            append(z, lh)
            append(lo, lh)
        append(lo, h)
        append(hi, h)
    z = prof[-1][0] if prof else 0.0
    if z < top:
        append(z, lh)
        append(top, lh)
    return prof


def adaptive_profile(meshes, z0, sp, quality):
    """Bambu's "Adaptive" button (layer_height_profile_adaptive + SlicingAdaptive::next_layer_height). meshes: the
    object's normal parts; z0: their lowest Z. quality 0 = finest (min layer height) .. 0.5 = around the layer
    height .. 1 = coarsest (max layer height). Runs in O(n log n) over the triangles (Bambu rescans per layer)."""
    lo_h, mid_h, hi_h = sp["min"], sp["layer_height"], sp["max"]
    dev = lo_h + (mid_h - lo_h) * 2 * quality if quality < 0.5 else hi_h + (mid_h - hi_h) * 2 * (1 - quality)
    faces = []  # (z_min, z_max, slope factor g): the facet allows a layer of dev * g (layer_height_from_slope)
    for m in meshes:
        v = m.v
        for a, b, c in m.triangles():
            a, b, c = 3 * a, 3 * b, 3 * c
            ux, uy, uz = v[b] - v[a], v[b + 1] - v[a + 1], v[b + 2] - v[a + 2]
            wx, wy, wz = v[c] - v[a], v[c + 1] - v[a + 1], v[c + 2] - v[a + 2]
            nx, ny, nz = uy * wz - uz * wy, uz * wx - ux * wz, ux * wy - uy * wx
            norm = math.sqrt(nx * nx + ny * ny + nz * nz)
            cos = abs(nz) / norm if norm else 0.0
            sin = math.sqrt(nx * nx + ny * ny) / norm if norm else 0.0
            g = 1 / 0.184 if cos <= 1e-5 else min(1 / 0.184, 1.44 * math.sqrt(sin / cos))
            za, zb, zc = v[a + 2] - z0, v[b + 2] - z0, v[c + 2] - z0
            faces.append((min(za, zb, zc), max(za, zb, zc), g))
    faces.sort(key=lambda f: (f[0], f[1]))
    n, top = len(faces), sp["height"]
    prof = [(0.0, sp["first"])] + ([(sp["first"], sp["first"])] if sp["fixed"] else [])
    print_z, entered, active = sp["first"], 0, []  # active: heap of (g, z_max) of facets starting below print_z
    while print_z + LAYER_EPS < top:
        while entered < n and faces[entered][0] < print_z:
            heapq.heappush(active, (faces[entered][2], faces[entered][1]))
            entered += 1
        while active and active[0][1] < print_z + LAYER_EPS:  # facets ending at or below this layer
            heapq.heappop(active)
        height = min(hi_h, dev * active[0][0]) if active else hi_h
        height = max(height, lo_h)
        if height > lo_h:  # facets starting inside the proposed layer
            j = entered
            while j < n and faces[j][0] < print_z + height:
                zmin, zmax, g = faces[j]
                j += 1
                if zmax < print_z + LAYER_EPS:
                    continue
                reduced, z_diff = dev * g, zmin - print_z
                if reduced < z_diff:
                    height = z_diff
                elif reduced < height:
                    height = reduced
            height = max(height, lo_h)
        height = min(height, hi_h)
        last = prof[-1][1]
        if height - last > LAYER_STEP:
            height = last + LAYER_STEP
        elif last - height > LAYER_STEP:
            height = last - LAYER_STEP
        prof.append((print_z, height))
        print_z += height
    gap = top - prof[-1][0]
    if gap > 0:
        prof.append((top, min(max(gap, lo_h), hi_h)))
    return prof


def smooth_profile(pairs, sp, radius=5, keep_min=False):
    """Bambu's "Smooth" button (smooth_height_profile: six biased Gaussian blurs; the first layer stays)."""
    prof = [c for p in pairs for c in p]
    skip = 4 if sp["fixed"] else 0
    radius = max(int(radius), 1)
    sigma = 0.3 * (radius - 1) + 0.8
    two_sq = 2 * sigma * sigma
    kernel = [math.exp(-(i - radius) ** 2 / two_sq) / math.sqrt(math.pi * two_sq) for i in range(2 * radius + 1)]
    span = sp["max"] - sp["min"]
    inv_span = 1 / span if span else 1.0
    for _ in range(6):
        if len(prof) - skip < 6:
            break
        out, size = prof[:skip], len(prof)
        for i in range(skip, size, 2):
            zi, hi = prof[i], prof[i + 1]
            total = weights = 0.0
            for j in range(max(i - 2 * radius, skip), min(i + 2 * radius, size - 2) + 1, 2):
                if abs(zi - prof[j]) * sp["layer_height"] <= radius * sp["layer_height"]:
                    w = kernel[radius + (j - i) // 2] * math.sqrt(abs(sp["max"] - prof[j + 1]) * inv_span)
                    total += w * prof[j + 1]
                    weights += w
            h = min(max(hi if weights == 0 else total / weights, sp["min"]), sp["max"])
            out += [zi, min(h, hi) if keep_min else h]
        prof = out
    return list(zip(prof[0::2], prof[1::2]))


def layer_summary(text, sp):
    """'N layers, a-b mm (uniform h mm: M layers)' for a stored profile, plus Bambu's reasons to ignore it."""
    uniform = len(profile_layers(ranges_profile([], sp), sp))
    probs = profile_problems(text, sp)
    if probs:
        return "IGNORED by Bambu Studio (prints uniform layers): " + "; ".join(probs), probs
    pairs = parse_profile(text)
    hs = [h for _, h in pairs]
    return ("%d layers, %.3f-%.3f mm (uniform %g mm: %d layers)"
            % (len(profile_layers(pairs, sp)), min(hs), max(hs), sp["layer_height"], uniform)), []


LAYER_KEYS = {"adaptive", "ranges", "profile", "smooth"}


def spec_layer_profile(lh, label, sp, meshes, z0, base):
    """A spec object's 'layer_heights' -> (profile text or None for uniform layers, summary). base: the template's
    profile text for this object when its geometry is unchanged, else None."""
    if lh == "none":
        return None, "%s: uniform %g mm layers (no variable layer height)" % (label, sp["layer_height"])
    if not isinstance(lh, dict) or not lh or set(lh) - LAYER_KEYS:
        raise Fail("%s: 'layer_heights' must be \"none\" or an object with one of 'adaptive', 'ranges', 'profile' "
                   "and optionally 'smooth' (got %r)" % (label, lh))
    modes = [k for k in ("adaptive", "ranges", "profile") if k in lh]
    if len(modes) > 1:
        raise Fail("%s: layer_heights: give only one of %s" % (label, " / ".join(modes)))
    number = lambda x: isinstance(x, (int, float)) and not isinstance(x, bool)
    if modes == ["adaptive"]:
        q = lh["adaptive"]
        if not number(q) or not 0 <= q <= 1:
            raise Fail("%s: layer_heights.adaptive is the quality 0..1 (0 finest, 1 coarsest), got %r" % (label, q))
        pairs, what = adaptive_profile(meshes, z0, sp, float(q)), "adaptive, quality %g" % q
    elif modes == ["ranges"]:
        rs = lh["ranges"]
        if not isinstance(rs, list) or not rs or not all(isinstance(r, list) and len(r) == 3 and all(map(number, r))
                                                         and r[0] < r[1] for r in rs):
            raise Fail("%s: layer_heights.ranges is a list of [z_from, z_to, layer_height] with z_from < z_to" % label)
        pairs, what = ranges_profile([tuple(map(float, r)) for r in rs], sp), "%d height range(s)" % len(rs)
    elif modes == ["profile"]:
        ps = lh["profile"]
        if not isinstance(ps, list) or not all(isinstance(p, list) and len(p) == 2 and all(map(number, p)) for p in ps):
            raise Fail("%s: layer_heights.profile is a list of [z, layer_height] points" % label)
        pairs, what = [tuple(map(float, p)) for p in ps], "explicit profile"
    else:
        if base is None:
            raise Fail("%s: layer_heights.smooth on its own smooths the template's variable layer height, but this "
                       "object has none (or its geometry changed); combine it with 'adaptive', 'ranges' or 'profile'"
                       % label)
        pairs, what = parse_profile(base), "template profile"
    if "smooth" in lh:
        s = {} if lh["smooth"] is True else lh["smooth"]
        if not isinstance(s, dict) or set(s) - {"radius", "keep_min"} or \
                not (isinstance(s.get("radius", 5), int) and 1 <= s.get("radius", 5) <= 10):
            raise Fail("%s: layer_heights.smooth is true or {\"radius\": 1..10, \"keep_min\": bool}" % label)
        radius, keep_min = s.get("radius", 5), bool(s.get("keep_min", False))
        pairs = smooth_profile(pairs, sp, radius, keep_min)
        what += ", smoothed (radius %d%s)" % (radius, ", keep min" if keep_min else "")
    text = format_profile(pairs)
    summary, probs = layer_summary(text, sp)
    if probs:
        raise Fail("%s: layer_heights (%s): Bambu Studio would ignore it: %s" % (label, what, "; ".join(probs)))
    return text, "%s: %s -> %s" % (label, what, summary)


# ---------------------------------------------------------------- build
def build(spec_path):
    base = os.path.dirname(os.path.abspath(spec_path))
    with open(spec_path) as fh:
        spec = json.load(fh)
    rel = lambda p: p if os.path.isabs(p) else os.path.join(base, p)
    template_path, out_path = rel(spec["template"]), rel(spec["output"])
    if os.path.abspath(template_path) == os.path.abspath(out_path):
        raise Fail("output must differ from the template (the template is read while writing)")
    tpl = open_project(template_path)
    if "Metadata/project_settings.config" not in tpl.names or tpl.model_settings is None:
        raise Fail("template is not a Bambu Studio project (missing Metadata/project_settings.config or "
                   "model_settings.config); open any model in Bambu Studio with the right printer/filament "
                   "and save it as the template")
    project = json.loads(json.dumps(tpl.settings))
    warns = []
    vw = version_warning(project_version(tpl), "The template")
    if vw:
        warns.append(vw)

    # filaments: keep only these template slots (ascending); every other filament number in the spec is a
    # position in this list
    keep = spec.get("filaments")
    if keep is not None:
        if any(o.get("source") for o in spec["objects"]) or any(p.get("source_plate") for p in spec.get("plates", [])):
            raise Fail("'filaments' cannot be combined with 'source'/'source_plate' links: carried painting and "
                       "settings use the template's filament numbers")
        keep_filaments(project, keep)
    # project-wide settings
    changed = {"print": set(), "filament": set()}
    for key, value in spec.get("project_settings", {}).items():
        v = format_value(key, value, project.get(key))
        check_key(key, v, project, "project", warns)
        project[key] = v
        changed[OPTIONS.get(key, {}).get("group", "print")].add(key)
    # filament colours: display/AMS-matching colour of a template filament slot (same preset, other colour)
    colours = {}
    n_fil = len(project.get("filament_colour", []))
    for slot, colour in spec.get("filament_colours", {}).items():
        if not str(slot).isdigit() or not 1 <= int(slot) <= n_fil:
            raise Fail("filament_colours: slot %r is not a filament of the template (1..%d)" % (slot, n_fil))
        if not re.fullmatch(r"#[0-9A-Fa-f]{6}([0-9A-Fa-f]{2})?", str(colour)):
            raise Fail("filament_colours: slot %s colour %r is not #RRGGBB" % (slot, colour))
        colours[int(slot)] = str(colour)[:7].upper() if spec.get("match_filaments") else str(colour).upper()
    filament_notes = []
    preloaded = {}  # STL path -> meshes read for neighbour-aware matching, handed to the object loop once each
    if spec.get("match_filaments"):
        mf = spec["match_filaments"]
        mf = {"lines": mf} if isinstance(mf, list) else mf
        lines = mf.get("lines") if isinstance(mf, dict) else None
        if not isinstance(lines, list) or not lines or not all(isinstance(l, str) for l in lines):
            raise Fail("match_filaments must be a list of filament lines, e.g. [\"PLA Basic\", \"PLA Matte\"], or "
                       "{\"lines\": [...], \"neighbours\": true, \"contrast_weight\": 5}")
        unknown = sorted(set(mf) - {"lines", "neighbours", "contrast_weight"})
        if unknown:
            raise Fail("match_filaments: unknown key(s) %s" % unknown)
        if not colours:
            raise Fail("match_filaments needs filament_colours (the wanted colour of each slot)")
        borders = None
        if mf.get("neighbours"):
            borders = {}
            for o in spec.get("objects", []):
                part_specs = [{"stl": o["stl"], "paint": o.get("paint")}] if "stl" in o else o.get("parts", [])
                for ps in part_specs:
                    if not ps.get("paint"):
                        continue
                    mesh = read_stl(rel(ps["stl"]))
                    with open(rel(ps["paint"])) as fh:
                        values = [int(x) for x in fh.read().split()]
                    if len(values) != len(mesh.soup) // 9:
                        raise Fail("paint file %s has %d values, the STL has %d triangles"
                                   % (ps["paint"], len(values), len(mesh.soup) // 9))
                    base_fil = ps.get("filament") or o.get("filament") or 1
                    for pair, length in paint_borders(mesh, values, base_fil).items():
                        borders[pair] = borders.get(pair, 0.0) + length
                    preloaded.setdefault(rel(ps["stl"]), []).append(mesh)
            if not any(i in colours and j in colours for i, j in borders):
                raise Fail("match_filaments neighbours: no borders between the filament_colours slots in the spec's "
                           "paint files (neighbour-aware matching needs painted parts)")
        weight = mf.get("contrast_weight", 5)
        if not isinstance(weight, (int, float)) or weight < 0:
            raise Fail("match_filaments contrast_weight must be a number >= 0")
        colours, filament_notes = match_filament_colours(project, colours, lines, borders, float(weight))
    for slot, colour in colours.items():
        for key in ("filament_colour", "filament_multi_colour"):
            if isinstance(project.get(key), list) and len(project[key]) == n_fil:
                project[key][slot - 1] = colour
    # Bambu Studio re-applies the system preset on load to every key not listed here, so changed keys must
    # be listed. Bambu omits the list when nothing differs: create it ([process, filament_1..N, printer]).
    if changed["print"] or changed["filament"]:
        n_fil = max(len(project.get("filament_settings_id", [])), 1)
        diffs = project.get("different_settings_to_system")
        if not isinstance(diffs, list):
            diffs = project["different_settings_to_system"] = [""] * (n_fil + 2)

        def merge(entry, keys):
            return ";".join(sorted(set(filter(None, entry.split(";"))) | keys))
        diffs[0] = merge(diffs[0], changed["print"])
        for i in range(1, len(diffs) - 1):  # [process, filament_1..N, printer]
            diffs[i] = merge(diffs[i], changed["filament"])

    # plates: count = longest of spec.plates and the highest plate an object names
    spec_plates = spec.get("plates", [])
    count = max([len(spec_plates), 1] + [int(o.get("plate", 1)) for o in spec["objects"]])
    if count > max_plates():
        raise Fail("%d plates requested; Bambu Studio allows at most %d" % (count, max_plates()))
    plate_controls = [plate_layer_controls(p, project, "plate %d" % (i + 1)) for i, p in enumerate(spec_plates)]
    plate_overrides = [plate_metadata({k: v for k, v in p.items() if k not in ("source_plate", "pauses", "filament_order")},
                                      project,
                                      "plate %d" % (i + 1)) for i, p in enumerate(spec_plates)]
    for meta, (seq_meta, _, _) in zip(plate_overrides, plate_controls):
        meta.update(seq_meta)
    plate_overrides += [{}] * (count - len(plate_overrides))
    # prime tower position: one value per plate (Bambu saves exactly one per plate). With fewer entries than
    # plates, Bambu's CLI put the extra plates' tower outside the right nozzle's reach on an H2D ("G-code in
    # unprintable area"), so new plates take plate 1's position.
    for key in ("wipe_tower_x", "wipe_tower_y"):
        v = project.get(key)
        if isinstance(v, list) and v:
            project[key] = (v + [v[0]] * count)[:count]

    # template objects, for 'source' links (spec written by `extract --spec`)
    tpl_num = tpl.object_index()
    tpl_by_num = {}
    for o in tpl.objects():
        tpl_by_num.setdefault(tpl_num[o["id"]], o)
    ex = tpl.extras()
    derived = any(o.get("source") for o in spec["objects"]) or any(p.get("source_plate") for p in spec_plates)
    unacked, acked = [], []  # (where, token, description)

    def judge(where, losses, drop):
        for token, text in losses:
            (acked if token in drop else unacked).append((where, token, text))

    # objects
    n_filaments = max(len(project.get("filament_settings_id", [])), 1)

    def filament(value, label):
        if value is None:
            return None
        if not isinstance(value, int) or not 1 <= value <= n_filaments:
            raise Fail("%s: filament must be an integer 1..%d (the template's filament slots)" % (label, n_filaments))
        return value

    objects, next_id, linked, trusted, layer_notes = [], 1, set(), set(), []
    for n, o in enumerate(spec["objects"]):
        if ("stl" in o) == ("parts" in o):
            raise Fail("object %d: give exactly one of 'stl' (single part) or 'parts' (list)" % (n + 1))
        normal_specs = [{"stl": o["stl"], "name": o.get("part_name"), "paint": o.get("paint")}] if "stl" in o else o["parts"]
        if not normal_specs:
            raise Fail("object %d: 'parts' is empty" % (n + 1))
        name = o.get("name") or os.path.splitext(os.path.basename(normal_specs[0]["stl"]))[0]
        plate = o.get("plate", 1)
        if not isinstance(plate, int) or plate < 1:
            raise Fail("%s: 'plate' must be an integer >= 1" % name)
        parts = []
        for ps in normal_specs:
            mesh = preloaded[rel(ps["stl"])].pop() if preloaded.get(rel(ps["stl"])) else read_stl(rel(ps["stl"]))
            if ps.get("paint"):
                read_paint(rel(ps["paint"]), mesh, n_filaments, name)
            parts.append({"name": ps.get("name") or os.path.basename(ps["stl"]), "subtype": "normal_part",
                          "mesh": mesh, "source": os.path.basename(ps["stl"]),
                          "filament": filament(ps.get("filament"), name),
                          "settings": {k: serialize_object_setting(k, v, project, warns) for k, v in ps.get("settings", {}).items()}})
        lo = [min(p["mesh"].bounds()[0][i] for p in parts) for i in range(3)]
        hi = [max(p["mesh"].bounds()[1][i] for p in parts) for i in range(3)]
        center = tuple((a + b) / 2 for a, b in zip(lo, hi))
        z0 = lo[2]
        for mi, mod in enumerate(o.get("modifiers", [])):
            if "box" in mod:
                mmesh = box_mesh(*mod["box"])
            elif "stl" in mod:
                mmesh = read_stl(rel(mod["stl"]))
            else:
                raise Fail("%s: modifier %d needs 'box' or 'stl'" % (name, mi))
            parts.append({"name": mod.get("name", "modifier %d" % (mi + 1)),
                          "subtype": mod.get("type", "modifier_part"), "mesh": mmesh,
                          "filament": filament(mod.get("filament"), name),
                          "settings": {k: serialize_object_setting(k, v, project, warns) for k, v in mod.get("settings", {}).items()},
                          "source": os.path.basename(mod.get("stl", ""))})
        carried, reuse, num = {}, None, None
        src_ref = o.get("source")
        if src_ref:
            num = src_ref.get("object") if isinstance(src_ref, dict) else None
            if num not in tpl_by_num:
                raise Fail("%s: 'source': {'object': %r} is not an object number of the template (1..%d)"
                           % (name, num, len(tpl_by_num)))
            linked.add(num)
            losses, carried = relink(tpl_by_num[num], num, parts, o, ex)
            judge("object %r (template object %d)" % (name, num), losses, set(o.get("drop", [])))
            reuse = carried.get("reuse")
        for key, p in zip(class_rank(parts), parts):
            if reuse is None or key not in reuse:
                bad = p["mesh"].problems()
                if bad:
                    hint = ""
                    if reuse is None and num is not None and any(sp["mesh"].problems() for sp in tpl_by_num[num]["parts"]):
                        hint = (" (the template object's mesh already had defects, which Bambu repairs on load; it can "
                                "only be kept as is while its STLs are unchanged, so repair the edited STL first)")
                    raise Fail("%s / %s: %s%s" % (name, p["name"], "; ".join(bad), hint))
        for key, p in zip(class_rank(parts), parts):
            p["id"] = next_id
            next_id += 1
            if reuse and key in reuse:
                # unchanged geometry: write the template's own mesh, part transform and part data
                sp = reuse[key]
                raw = sp["raw"]
                attrs = [{k: v for k, v in t.items() if k not in NO_CARRY_ATTRS} for t in raw.tri_attrs] \
                    if raw.tri_attrs else None
                p["local"] = Mesh(raw.v, raw.f, None, attrs if attrs and any(attrs) else None)
                p["ct"], p["el"] = sp["ct"], sp["el"]
                trusted.add(str(p["id"]))
            elif reuse:
                # modifier added to a carried object: from STL coordinates into the template object's own frame
                d = carried["offset"]
                p["local"] = p["mesh"].moved(-d[0], -d[1], -d[2]).transformed(invert(tpl_by_num[num]["transform"]))
            else:
                p["local"] = p["mesh"].moved(-center[0], -center[1], -center[2])
        if "position" not in o:
            raise Fail("%s: 'position': [x, y] on its plate is required" % name)
        px, py = o["position"][:2]
        ox, oy = plate_origin(plate, count, project)
        matrix = None
        if reuse:
            # same placement rule as below, applied to the template object's own transform
            d = carried["offset"]
            matrix = list(tpl_by_num[num]["transform"])
            for i, s in enumerate((d[0] + ox + px - center[0], d[1] + oy + py - center[1], d[2] - z0)):
                matrix[9 + i] += s
        obj = {"id": next_id, "name": name, "file": "object_%d.model" % (n + 1), "parts": parts, "plate": plate,
               "filament": filament(o.get("filament", 1), name), "carried": carried, "matrix": matrix,
               "source_num": num,
               "settings": {k: serialize_object_setting(k, v, project, warns) for k, v in o.get("settings", {}).items()},
               "center": center, "transform": (ox + px, oy + py, center[2] - z0)}
        next_id += 1
        if "layer_heights" in o:
            sp = slicing_params(project, obj["settings"], hi[2] - z0)
            tpl_profile = ex["layer_profile"].get(num) if carried.get("same_geometry") else None
            text, note = spec_layer_profile(o["layer_heights"], name, sp,
                                            [p["mesh"] for p in parts if p["subtype"] == "normal_part"], z0, tpl_profile)
            carried.pop("profile", None)
            if text is not None:
                carried["profile"] = text
            obj["layer_note"] = note
            layer_notes.append(note)
        objects.append(obj)

    # plate-bound data: colour changes / pauses follow 'source_plate' links
    top_drop = set(spec.get("drop", []))
    carried_gcode = {}
    for i, sp in enumerate(spec_plates, 1):
        src = sp.get("source_plate")
        if src in ex["custom_gcode"]:
            carried_gcode[i] = ex["custom_gcode"][src]
            before = {tpl_num[oid] for oid, pl in tpl.plate_of().items() if pl == src}
            now = {o["source_num"] for o in objects if o["plate"] == i}
            changed_geo = any(o["plate"] == i and o["source_num"] and not o["carried"].get("same_geometry")
                              for o in objects)
            if before != now or changed_geo:
                warns.append("plate %d: colour changes / pauses carried from template plate %d, but the plate's "
                             "objects changed; check their layer heights in Bambu Studio" % (i, src))
    uncarried_gcode = sorted(set(ex["custom_gcode"]) - {sp.get("source_plate") for sp in spec_plates})
    if derived:
        judge("project", [("custom_gcode:%d" % p, "colour changes / pauses on template plate %d" % p)
                          for p in uncarried_gcode] + package_losses(tpl), top_drop)
        gone = sorted(set(tpl_by_num) - linked)
        if gone:
            warns.append("template objects not in this spec (removed from the project): %s"
                         % ", ".join("%d %r" % (k, tpl_by_num[k]["name"]) for k in gone))
    else:
        held = template_summary(tpl) + [t for _, t in package_losses(tpl)]
        if held:
            warns.append("The template's own objects/plates hold: %s. This spec has no 'source' links, so none of it "
                         "is in the output (template objects are never copied). If these STLs came from that "
                         "project, rebuild from `extract --spec` instead, which keeps it." % "; ".join(held))
    tpl_names = {o["name"]: k for k, o in tpl_by_num.items()}
    for o in objects:
        k = tpl_names.get(o["name"])
        if o["source_num"] is None and k is not None and k not in linked:
            src = tpl_by_num[k]
            if object_settings_only(src["settings"]) or any(part_settings_only(p["settings"]) or p["mesh"].tri_data
                                                            for p in src["parts"]) or \
                    any(k in ex[key] for key in ("brim_ears", "layer_profile", "layer_ranges", "cut")):
                warns.append("object %r has the name of template object %d but no 'source' link: its per-object "
                             "settings, painting, brim ears etc. are not carried" % (o["name"], k))
    if unacked:
        raise Fail("this build would strip data from the template project; nothing written:\n  " +
                   "\n  ".join("%s: %s   [drop token: %s]" % (w, t, tok) for w, tok, t in unacked) +
                   "\nKeep the data (restore the setting/part, or use the unchanged STL from `extract --spec`), or, "
                   "after telling the user, add the token to that object's \"drop\" list (\"project\" items: the "
                   "spec's top-level \"drop\" list).")
    for where, token, text in acked:
        warns.append("NOT CARRIED (accepted via drop %r): %s: %s" % (token, where, text))

    files = {}
    files["3D/3dmodel.model"] = render_main_model(objects, spec.get("title", os.path.splitext(os.path.basename(out_path))[0]),
                                                  tpl.model)
    files["3D/_rels/3dmodel.model.rels"] = (
        '<?xml version="1.0" encoding="UTF-8"?>\n<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">\n'
        + "".join(' <Relationship Target="/3D/Objects/%s" Id="rel-%d" Type="%s"/>\n' % (o["file"], i + 1, REL_3DMODEL)
                  for i, o in enumerate(objects)) + "</Relationships>\n")
    streams = {}  # mesh files: written chunk by chunk
    for o in objects:
        streams["3D/Objects/" + o["file"]] = (lambda o=o: itertools.chain(
            ['<?xml version="1.0" encoding="UTF-8"?>\n' + MODEL_HEADER + "\n"
             ' <metadata name="BambuStudio:3mfVersion">1</metadata>\n <resources>\n'],
            itertools.chain.from_iterable(mesh_object_xml(p["id"], p["local"]) for p in o["parts"]),
            [" </resources>\n <build/>\n</model>\n"]))
    kept = {n for n, kind in ex["files"].items()
            if kind == "copy" and not (PLATE_THUMB.match(n) and int(PLATE_THUMB.match(n).group(1)) > count)}
    # SVG sources of carried emboss parts
    kept |= {c.get("filepath3mf").lstrip("/") for o in objects for p in o["parts"] if p.get("el") is not None
             for c in p["el"] if c.tag == "BambuStudioShape" and c.get("filepath3mf")} & tpl.names
    files["Metadata/model_settings.config"] = render_model_settings(objects, tpl, count, plate_overrides, kept, keep)
    if "Metadata/filament_sequence.json" in tpl.names:
        files["Metadata/filament_sequence.json"] = json.dumps(
            {"plate_%d" % i: {"nozzle_sequence": [], "optimal_assignment": [], "sequence": []} for i in range(1, count + 1)},
            separators=(",", ":"))
    files["Metadata/project_settings.config"] = json.dumps(project, indent=4)
    files.update(render_bound_files(objects))
    gcode_plates = {i: copy.deepcopy(pl) for i, pl in carried_gcode.items()}
    for i, (_, tops, _) in enumerate(plate_controls, 1):
        if not tops:
            continue
        if any(o.get("layer_heights") or {"layer_height", "initial_layer_print_height"} & set(o.get("settings", {}))
               for o in spec["objects"] if o.get("plate", 1) == i):
            warns.append("plate %d: pauses and filament_order assume the project's uniform layers, but an object on "
                         "it has its own layer heights; check the pause layer in Bambu Studio" % i)
        pl = gcode_plates.get(i)
        if pl is None:
            pl = ET.Element("plate")
            ET.SubElement(pl, "plate_info", {"id": str(i)})
            ET.SubElement(pl, "mode", {"value": "MultiAsSingle"})
        mode = pl.find("mode")
        if mode is not None:
            pl.remove(mode)
        for top in tops:
            # what Bambu writes for Add Pause (bbs_3mf _add_custom_gcode_per_print_z_file_to_archive): type 1 = PausePrint
            pl.append(ET.Element("layer", {"top_z": "%.10g" % top, "type": "1", "extruder": "1", "color": "", "extra": "",
                                           "gcode": str(project.get("machine_pause_gcode", "M400 U1"))}))
        pl.append(mode if mode is not None else ET.Element("mode", {"value": "MultiAsSingle"}))
        gcode_plates[i] = pl
    if gcode_plates:
        root = ET.Element("custom_gcodes_per_layer")
        for i, pl in sorted(gcode_plates.items()):
            pl.find("plate_info").set("id", str(i))
            root.append(pl)
        files[GCODE_FILE] = '<?xml version="1.0" encoding="utf-8"?>\n' + ET.tostring(root, encoding="unicode") + "\n"

    tmp = out_path + ".tmp-build"
    with zipfile.ZipFile(tmp, "w", zipfile.ZIP_DEFLATED) as zout:
        for info in tpl.zip.infolist():
            if info.filename in kept:
                zout.writestr(info.filename, tpl.zip.read(info.filename))
        for n, data in files.items():
            zout.writestr(n, data)
        for n, chunks in streams.items():
            with zout.open(n, "w") as fh:
                for chunk in chunks():
                    fh.write(chunk.encode("utf-8"))
    # carried profiles Bambu already ignores in the template (e.g. left over from before a cut) stay as Bambu saved them
    stale = set()
    for k, o in enumerate(objects, 1):
        if o["carried"].get("profile") is not None and "layer_note" not in o:
            normal = [p["mesh"] for p in tpl_by_num[o["source_num"]]["parts"] if p["subtype"] == "normal_part"]
            sp = slicing_params(tpl.settings, object_settings_only(tpl_by_num[o["source_num"]]["settings"]),
                                max(m.bounds()[1][2] for m in normal) - min(m.bounds()[0][2] for m in normal))
            if profile_problems(o["carried"]["profile"], sp):
                stale.add(k)
    try:
        report = verify(tmp, strict=True, allow_overlap=bool(spec.get("allow_overlap", False)), trusted=trusted,
                        stale_profiles=stale)
    except Exception:
        os.remove(tmp)
        raise
    if report["errors"]:
        os.remove(tmp)
        raise Fail("built file failed verification, nothing written:\n  " + "\n  ".join(report["errors"]))
    os.replace(tmp, out_path)
    # the built file carries the template's version stamp, so verify's version warning repeats the template one
    merged = warns + [w for w in report["warnings"] if not w.startswith("This project was saved by")]
    kept_defects = [w for w in merged if w.endswith(TRUSTED_DEFECT)]
    if kept_defects:
        # the extract --spec note already named these objects; one line instead of one per part
        merged = [w for w in merged if not w.endswith(TRUSTED_DEFECT)] + [
            "%d part(s) kept with mesh defects exactly as the template has them; Bambu repairs them on load "
            "(`verify` lists them)" % len(kept_defects)]
    report["warnings"] = list(dict.fromkeys(merged))
    report["carried"] = carried_summary(objects, carried_gcode)
    report["layer_heights"] = layer_notes
    report["filaments"] = filament_notes
    report["layer_controls"] = [n for _, _, notes in plate_controls for n in notes]
    return out_path, report


TRUSTED_DEFECT = " (unchanged from the template; Bambu repairs it on load)"


def carried_summary(objects, carried_gcode):
    out = []
    tri = sum(o["carried"].get("painted_triangles", 0) for o in objects)
    n_tri = sum(1 for o in objects if o["carried"].get("painted_triangles"))
    if tri:
        out.append("painting on %s triangles (%d object(s))" % ("{:,}".format(tri), n_tri))
    for key, label in (("brim", "brim ears"), ("profile", "variable layer height"), ("ranges", "height-range modifiers"),
                       ("cut", "cut data")):
        n = sum(1 for o in objects if o["carried"].get(key) is not None and not (key == "profile" and "layer_note" in o))
        if n:
            out.append("%s on %d object(s)" % (label, n))
    n = sum(o["carried"].get("editable", 0) for o in objects)
    if n:
        out.append("editable text/SVG emboss on %d part(s)" % n)
    linked = sum(1 for o in objects if o["source_num"])
    if linked:
        out.insert(0, "%d object(s) linked to the template (settings audited)" % linked)
    if carried_gcode:
        out.append("colour changes / pauses on plate(s) %s" % ", ".join(map(str, sorted(carried_gcode))))
    return out


def render_main_model(objects, title, tpl_model):
    meta = {m.get("name"): (m.text or "") for m in tpl_model.findall("m:metadata", NS)}
    keep = [("Application", meta.get("Application", "BambuStudio")), ("BambuStudio:3mfVersion", "1"), ("Title", title)]
    out = ['<?xml version="1.0" encoding="UTF-8"?>', MODEL_HEADER]
    out += [" <metadata name=%s>%s</metadata>" % (quoteattr(k), escape(v)) for k, v in keep]
    out.append(" <resources>")
    for o in objects:
        out.append('  <object id="%d" p:UUID="%s" type="model">' % (o["id"], uuid.uuid4()))
        out.append("   <components>")
        out += ['    <component p:path="/3D/Objects/%s" objectid="%d" p:UUID="%s" transform="%s"/>'
                % (o["file"], p["id"], uuid.uuid4(), mat(p["ct"]) if p.get("ct") else IDENTITY) for p in o["parts"]]
        out += ["   </components>", "  </object>"]
    out.append(' </resources>\n <build p:UUID="%s">' % uuid.uuid4())
    out += ['  <item objectid="%d" p:UUID="%s" transform="%s" printable="1"/>' % (o["id"], uuid.uuid4(), item_transform(o))
            for o in objects]
    out += [" </build>", "</model>", ""]
    return "\n".join(out)


def mat(t):
    """12-number 3MF transform at full precision (rotations do not survive 6 decimals unchanged)."""
    return " ".join("0" if abs(x) < 1e-15 else "%.10g" % x for x in t)


def item_transform(o):
    if o.get("matrix"):
        return mat(o["matrix"])
    x, y, z = o["transform"]
    return "1 0 0 0 1 0 0 0 1 %s %s %s" % (num(x), num(y), num(z))


def is_filament_vector(key):
    return (OPTIONS.get(key, {}).get("group") == "filament" or key.startswith("filament_")
            or key in ("default_filament_colour", "flush_volumes_vector"))


# Project-only key (Bambu Studio 02.09.02+, PresetBundle.cpp store_filament_dev_value_counts): one entry per
# variable-length filament option, "<key>:<count of filament 1>,<count of filament 2>,...". It is not itself a
# per-filament vector. Bambu uses an entry only when it has one positive count per filament summing to the
# option's length; otherwise it guesses from the presets, then an even split.
FILAMENT_DEV_VALUE_COUNT = "filament_dev_value_count"


# Optional vectors Bambu saves only when some entry is non-empty and resizes on load (PresetBundle.cpp
# load_config_file_config): [process, filament_1..N, printer] and [filament_1..N].
GROUP_KEYS_N2 = ("inherits_group", "compatible_machine_expression_group")
GROUP_KEYS_N = ("compatible_process_expression_group",)


def filament_dev_counts(project, n):
    """{option: [values per filament]} from filament_dev_value_count, only the entries Bambu would use."""
    out = {}
    entries = project.get(FILAMENT_DEV_VALUE_COUNT)
    for entry in entries if isinstance(entries, list) else []:
        key, sep, text = str(entry).partition(":")
        if not sep or not re.fullmatch(r"\d+(,\d+)*", text):
            continue
        counts = [int(c) for c in text.split(",")]
        v = project.get(key)
        if len(counts) == n and all(counts) and isinstance(v, list) and sum(counts) == len(v):
            out[key] = counts
    return out


def filament_blocks(project, key, n):
    """Value indices of each filament slot (0-based slot -> [index, ...]) in the per-filament vector `key`.
    Vectors hold `stride` values per filament: one per extruder variant (listed in filament_self_index), a
    fixed block such as the AMS drying tables, or a per-filament count saved in filament_dev_value_count."""
    if key == FILAMENT_DEV_VALUE_COUNT:
        raise Fail("%s is not a per-filament vector (one entry per variable-length option)" % key)
    counts = filament_dev_counts(project, n).get(key)
    if counts:
        starts = [sum(counts[:i]) for i in range(n)]
        return [list(range(s, s + c)) for s, c in zip(starts, counts)]
    v, self_index = project[key], project.get("filament_self_index")
    if isinstance(self_index, list) and len(v) == len(self_index) and len(v) != n:
        blocks = [[] for _ in range(n)]
        for i, s in enumerate(self_index):
            blocks[int(s) - 1].append(i)
        return blocks
    if len(v) % n == 0:
        s = len(v) // n
        return [list(range(i * s, (i + 1) * s)) for i in range(n)]
    raise Fail("%s has %d values, not a multiple of the %d filaments" % (key, len(v), n))


def keep_filaments(project, keep):
    """Reduce the project to the template filament slots in `keep` (1-based, ascending), renumbered 1..len(keep).
    flush_volumes_matrix holds one n x n matrix per extruder; different_settings_to_system, inherits_group and
    compatible_machine_expression_group are [process, filament_1..N, printer], compatible_process_expression_group
    is [filament_1..N] (PresetBundle::load_config_file_config resizes them to those lengths); other per-filament
    vectors follow filament_blocks."""
    n = len(project.get("filament_settings_id", []))
    if (not isinstance(keep, list) or not keep or not all(isinstance(k, int) and 1 <= k <= n for k in keep)
            or keep != sorted(set(keep))):
        raise Fail("'filaments' must be ascending distinct template filament numbers 1..%d" % n)
    idx = [k - 1 for k in keep]
    pos = {k: i + 1 for i, k in enumerate(keep)}
    self_index = project.get("filament_self_index")
    dev_counts = filament_dev_counts(project, n)
    for key, v in list(project.items()):
        if not isinstance(v, list) or key in ("filament_self_index", FILAMENT_DEV_VALUE_COUNT):
            continue
        if key == "flush_volumes_matrix":
            if len(v) % (n * n):
                raise Fail("flush_volumes_matrix has %d values, not a multiple of %d x %d" % (len(v), n, n))
            project[key] = [v[e * n * n + i * n + j] for e in range(len(v) // (n * n)) for i in idx for j in idx]
        elif key == "different_settings_to_system":
            if len(v) != n + 2:
                raise Fail("different_settings_to_system has %d entries, expected %d" % (len(v), n + 2))
            project[key] = [v[0]] + [v[i + 1] for i in idx] + [v[-1]]
        elif key in GROUP_KEYS_N2:
            v = (v + [""] * (n + 2))[:n + 2]
            project[key] = [v[0]] + [v[i + 1] for i in idx] + [v[-1]]
        elif key in GROUP_KEYS_N:
            v = (v + [""] * n)[:n]
            project[key] = [v[i] for i in idx]
        elif is_filament_vector(key):
            blocks = filament_blocks(project, key, n)
            project[key] = [v[j] for i in idx for j in blocks[i]]
    if isinstance(self_index, list):
        project["filament_self_index"] = [str(pos[int(s)]) for s in self_index if int(s) in pos]
    if isinstance(project.get(FILAMENT_DEV_VALUE_COUNT), list):
        # entries Bambu would ignore are dropped: after the trim they would no longer describe their option
        project[FILAMENT_DEV_VALUE_COUNT] = ["%s:%s" % (k, ",".join(str(c[i]) for i in idx))
                                             for k, c in dev_counts.items()]
    for key, v in project.items():  # scalar filament references (wall_filament, support_filament, ...)
        if key.endswith("_filament") and isinstance(v, str) and v.isdigit() and int(v):
            if int(v) not in pos:
                raise Fail("%s uses filament %s, which 'filaments' removes" % (key, v))
            project[key] = str(pos[int(v)])


# ---------------------------------------------------------------- filament colour matching
_COLOURS = None


def filament_colours_catalog():
    """Bambu's official filament colours (bambu_filament_colours.json, refreshed by `update-catalog`):
    [{line, fila_id, name, code, colours: ['#RRGGBB', ...]}]. Gradient/multi-colour spools list several colours."""
    global _COLOURS
    if _COLOURS is None:
        if not os.path.exists(COLOURS_PATH):
            raise Fail("no filament colour catalog (%s); run `bambu3mf.py update-catalog --write`" % COLOURS_PATH)
        _COLOURS = load_json(COLOURS_PATH)["colours"]
    return _COLOURS


def generate_filament_colours(text):
    """Trim Bambu's resources/profiles/BBL/filament/filaments_color_codes.json to what matching needs."""
    out = []
    for e in json.loads(text)["data"]:
        out.append({"line": e["fila_type"], "fila_id": e["fila_id"], "name": e["fila_color_name"].get("en", ""),
                    "code": e.get("fila_color_code", ""), "colours": [c[:7].upper() for c in e["fila_color"]]})
    out.sort(key=lambda c: (c["line"], c["name"]))
    return out


def line_name(s):
    """'Bambu PLA Matte' / 'pla matte' -> catalog line key 'pla matte'."""
    s = " ".join(str(s).split()).lower()
    return s[len("bambu "):] if s.startswith("bambu ") else s


def hex_to_lab(h):
    """sRGB '#RRGGBB' -> CIE L*a*b* (D65)."""
    rgb = [int(h[i:i + 2], 16) / 255.0 for i in (1, 3, 5)]
    r, g, b = [c / 12.92 if c <= 0.04045 else ((c + 0.055) / 1.055) ** 2.4 for c in rgb]
    xyz = (0.4124564 * r + 0.3575761 * g + 0.1804375 * b,
           0.2126729 * r + 0.7151522 * g + 0.0721750 * b,
           0.0193339 * r + 0.1191920 * g + 0.9503041 * b)
    f = [t ** (1 / 3) if t > 216 / 24389 else (24389 / 27 * t + 16) / 116
         for t in (xyz[0] / 0.95047, xyz[1] / 1.0, xyz[2] / 1.08883)]
    return 116 * f[1] - 16, 500 * (f[0] - f[1]), 200 * (f[1] - f[2])


def delta_e00(lab1, lab2):
    """CIEDE2000 colour difference (Sharma, Wu, Dalal 2005)."""
    L1, a1, b1 = lab1
    L2, a2, b2 = lab2
    cbar = (math.hypot(a1, b1) + math.hypot(a2, b2)) / 2
    g = 0.5 * (1 - math.sqrt(cbar ** 7 / (cbar ** 7 + 25 ** 7)))
    a1p, a2p = (1 + g) * a1, (1 + g) * a2
    c1p, c2p = math.hypot(a1p, b1), math.hypot(a2p, b2)
    h1p = math.degrees(math.atan2(b1, a1p)) % 360 if c1p else 0.0
    h2p = math.degrees(math.atan2(b2, a2p)) % 360 if c2p else 0.0
    dLp, dCp = L2 - L1, c2p - c1p
    dh = h2p - h1p
    if c1p * c2p == 0:
        dh = 0.0
    elif dh > 180:
        dh -= 360
    elif dh < -180:
        dh += 360
    dHp = 2 * math.sqrt(c1p * c2p) * math.sin(math.radians(dh / 2))
    Lbp, Cbp = (L1 + L2) / 2, (c1p + c2p) / 2
    if c1p * c2p == 0:
        hbp = h1p + h2p
    elif abs(h1p - h2p) <= 180:
        hbp = (h1p + h2p) / 2
    else:
        hbp = (h1p + h2p + 360) / 2 if h1p + h2p < 360 else (h1p + h2p - 360) / 2
    t = (1 - 0.17 * math.cos(math.radians(hbp - 30)) + 0.24 * math.cos(math.radians(2 * hbp))
         + 0.32 * math.cos(math.radians(3 * hbp + 6)) - 0.20 * math.cos(math.radians(4 * hbp - 63)))
    sl = 1 + 0.015 * (Lbp - 50) ** 2 / math.sqrt(20 + (Lbp - 50) ** 2)
    sc, sh = 1 + 0.045 * Cbp, 1 + 0.015 * Cbp * t
    rt = (-2 * math.sqrt(Cbp ** 7 / (Cbp ** 7 + 25 ** 7))
          * math.sin(math.radians(60 * math.exp(-((hbp - 275) / 25) ** 2))))
    return math.sqrt((dLp / sl) ** 2 + (dCp / sc) ** 2 + (dHp / sh) ** 2 + rt * (dCp / sc) * (dHp / sh))


def colour_candidates(lines):
    """Single-colour catalog entries of the given lines (names as in the catalog, 'Bambu ' prefix optional)."""
    cat = filament_colours_catalog()
    known = {}
    for c in cat:
        known.setdefault(line_name(c["line"]), c["line"])
    wanted = [line_name(l) for l in lines]
    unknown = [l for l, w in zip(lines, wanted) if w not in known]
    if unknown:
        raise Fail("unknown filament line(s) %s; the catalog has: %s" % (unknown, ", ".join(sorted(known.values()))))
    return [c for c in cat if line_name(c["line"]) in wanted and len(c["colours"]) == 1]


def nearest_colours(colour, candidates, top=1):
    lab = hex_to_lab(colour)
    scored = sorted(((delta_e00(lab, hex_to_lab(c["colours"][0])), c) for c in candidates), key=lambda x: x[0])
    return scored[:top]


def paint_borders(mesh, values, base_filament):
    """Border length between filaments on a painted mesh: {(i, j): mm} with i < j, filament numbers 1-based.
    `values` holds one filament per STL triangle (0 = unpainted -> base_filament). Only edges between nearly
    coplanar triangles count, so a painted face's rim against the unpainted side walls is not a border."""
    v, f = mesh.v, mesh.f
    fil, normals = [], []
    for k, t in enumerate(mesh.kept):
        fil.append(values[t] or base_filament)
        a, b, c = 3 * f[3 * k], 3 * f[3 * k + 1], 3 * f[3 * k + 2]
        ux, uy, uz = v[b] - v[a], v[b + 1] - v[a + 1], v[b + 2] - v[a + 2]
        wx, wy, wz = v[c] - v[a], v[c + 1] - v[a + 1], v[c + 2] - v[a + 2]
        nx, ny, nz = uy * wz - uz * wy, uz * wx - ux * wz, ux * wy - uy * wx
        ln = math.sqrt(nx * nx + ny * ny + nz * nz) or 1.0
        normals.append((nx / ln, ny / ln, nz / ln))
    nv = len(v) // 3 + 1
    first = {}  # undirected edge -> first face using it
    borders = {}
    for k in range(len(fil)):
        tri = (f[3 * k], f[3 * k + 1], f[3 * k + 2])
        for a, b in ((tri[0], tri[1]), (tri[1], tri[2]), (tri[2], tri[0])):
            key = a * nv + b if a < b else b * nv + a
            other = first.pop(key, None)
            if other is None:
                first[key] = k
                continue
            p, q = fil[k], fil[other]
            if p == q:
                continue
            n1, n2 = normals[k], normals[other]
            if n1[0] * n2[0] + n1[1] * n2[1] + n1[2] * n2[2] < 0.99:
                continue
            length = math.dist(mesh.point(a), mesh.point(b))
            pair = (p, q) if p < q else (q, p)
            borders[pair] = borders.get(pair, 0.0) + length
    return borders


def choose_spools(wanted, usable, old_lines, borders=None, weight=5.0, budget=50000):
    """Pick one catalog spool per wanted slot -> {slot: (dE00, spool)}.
    Without borders: the nearest spool per slot (ties keep the slot's current line).
    With borders {(i, j): length}: the combination of distinct spools minimising
        sum of each slot's dE00 + weight * sum over touching slot pairs of share(i, j) * |dLab_ij - dLab'_ij|
    i.e. it also keeps the colour difference across each border, weighted by that border's share of all borders.
    Searches every combination of each slot's k nearest spools, k chosen so k^slots <= budget."""
    slots = sorted(wanted)
    labs = {}
    lab = lambda h: labs.setdefault(h, hex_to_lab(h))
    ranked = {s: nearest_colours(wanted[s], usable, len(usable)) for s in slots}
    switch = lambda s, c: 0.01 if c["line"] != old_lines.get(s) else 0.0  # tie-break: keep the slot's preset
    if not borders:
        return {s: min((r for r in ranked[s] if r[0] <= ranked[s][0][0] + 0.1),
                       key=lambda r: r[1]["line"] != old_lines.get(s)) for s in slots}
    total = sum(l for (i, j), l in borders.items() if i in wanted and j in wanted)
    pairs = [(slots.index(i), slots.index(j), l / total) for (i, j), l in borders.items()
             if i in wanted and j in wanted and total]
    k = max(2, min(12, int(budget ** (1.0 / len(slots)))))
    cands = []
    for s in slots:
        cands.append([(de + switch(s, c), c, lab(c["colours"][0])) for de, c in ranked[s][:k]])
    want = [lab(wanted[s]) for s in slots]
    target = {(i, j): [want[i][d] - want[j][d] for d in range(3)] for i, j, _ in pairs}
    best, best_cost = None, None
    for distinct in (True, False):
        for combo in itertools.product(*cands):
            if distinct and len({(c[1]["line"], c[1]["name"]) for c in combo}) < len(combo):
                continue
            cost = sum(c[0] for c in combo)
            if best_cost is not None and cost >= best_cost:
                continue
            for i, j, share in pairs:
                t, a, b = target[(i, j)], combo[i][2], combo[j][2]
                cost += weight * share * math.sqrt(sum((a[d] - b[d] - t[d]) ** 2 for d in range(3)))
            if best_cost is None or cost < best_cost:
                best, best_cost = combo, cost
        if best is not None:
            break
    return {s: (delta_e00(lab(wanted[s]), c[2]), c[1]) for s, c in zip(slots, best)}


def border_contrast_error(wanted, picked, borders):
    """Share-weighted mean |dLab_ij - dLab'_ij| over the borders between wanted slots."""
    pairs = [(i, j, l) for (i, j), l in borders.items() if i in wanted and j in wanted]
    total = sum(l for _, _, l in pairs)
    if not total:
        return 0.0
    err = 0.0
    for i, j, l in pairs:
        a, b = hex_to_lab(wanted[i]), hex_to_lab(wanted[j])
        a2, b2 = hex_to_lab(picked[i]), hex_to_lab(picked[j])
        err += l / total * math.sqrt(sum(((a[d] - b[d]) - (a2[d] - b2[d])) ** 2 for d in range(3)))
    return err


def match_filament_colours(project, wanted, lines, borders=None, weight=5.0):
    """Snap each wanted slot colour {slot(1-based): '#RRGGBB'} to official colours of `lines`: per slot the
    nearest, or with `borders` (see paint_borders) the distinct-spool combination that also keeps the colour
    contrast across the borders between slots (choose_spools).
    A slot may change line (e.g. PLA Basic -> PLA Matte) only to a line another template slot already uses:
    that slot's preset values (every filament-group setting, filament_settings_id, filament_ids and its
    different_settings_to_system entry) are copied over, so nothing is invented. Returns (colours, notes)."""
    n = len(project.get("filament_settings_id", []))
    ids = project.get("filament_ids")
    if not isinstance(ids, list) or len(ids) != n:
        raise Fail("match_filaments: the template has no filament_ids per filament slot")
    cat = filament_colours_catalog()
    line_of_id = {c["fila_id"]: c["line"] for c in cat}
    candidates = colour_candidates(lines)
    donors = {}
    for i, fid in enumerate(ids):
        if fid in line_of_id:
            donors.setdefault(line_of_id[fid], i)
    usable = [c for c in candidates if c["line"] in donors]
    notes = []
    missing = sorted({c["line"] for c in candidates} - set(donors))
    if missing:
        notes.append("not offered: %s (the template has no slot with that filament preset to copy settings from; "
                     "add one in Bambu Studio and re-save the template)" % ", ".join(missing))
    if not usable:
        raise Fail("match_filaments: none of %s is a filament preset of the template (its slots use %s)"
                   % (lines, sorted(set(ids))))
    copy_keys = [k for k, v in project.items() if isinstance(v, list) and k not in ("filament_colour", "filament_multi_colour")
                 and (OPTIONS.get(k, {}).get("group") == "filament" or k in ("filament_settings_id", "filament_ids"))]
    # donors are read from the template as it was, so a slot switched earlier in the loop never acts as a donor
    orig = {k: list(project[k]) for k in copy_keys + ["different_settings_to_system", *GROUP_KEYS_N2, *GROUP_KEYS_N]
            if isinstance(project.get(k), list)}
    out, chosen = {}, {}
    old_lines = {s: line_of_id.get(orig["filament_ids"][s - 1]) for s in wanted}
    picks = choose_spools(wanted, usable, old_lines, borders, weight)
    if borders:
        total = sum(borders.values())
        shares = sorted(((l / total, i, j) for (i, j), l in borders.items()), reverse=True)
        notes.append("neighbour-aware (contrast_weight %g); borders between filaments from the paint: %s"
                     % (weight, ", ".join("%d-%d %.0f%%" % (i, j, 100 * s) for s, i, j in shares[:6])))
        nearest = choose_spools(wanted, usable, old_lines)
        for label, p in (("per-colour nearest", nearest), ("chosen", picks)):
            notes.append("%s: total dE00 %.1f, border contrast error %.1f" % (
                label, sum(de for de, _ in p.values()),
                border_contrast_error(wanted, {s: c["colours"][0] for s, (_, c) in p.items()}, borders)))
    for slot, colour in sorted(wanted.items()):
        i = slot - 1
        old_preset, old_line = orig["filament_settings_id"][i], old_lines[slot]
        de, best = picks[slot]
        if best["line"] != old_line:
            d = donors[best["line"]]
            for k in copy_keys:
                try:
                    blocks = filament_blocks(project, k, n)
                except Fail:
                    continue  # one value shared by every filament (Bambu saves some that way): nothing per slot
                if len(blocks[i]) != len(blocks[d]):
                    raise Fail("%s: filaments %d and %d hold different value counts" % (k, slot, d + 1))
                for a, b in zip(blocks[i], blocks[d]):
                    project[k][a] = orig[k][b]
            for key in ("different_settings_to_system",) + GROUP_KEYS_N2:
                vals = orig.get(key)
                if isinstance(vals, list) and len(vals) == n + 2:
                    project[key][i + 1] = vals[d + 1]
            for key in GROUP_KEYS_N:
                vals = orig.get(key)
                if isinstance(vals, list) and len(vals) == n:
                    project[key][i] = vals[d]
            notes.append("filament %d: preset %s -> %s (settings copied from template filament %d)"
                         % (slot, old_preset, orig["filament_settings_id"][d], d + 1))
        hexc = best["colours"][0]
        out[slot] = hexc
        chosen.setdefault(hexc + best["line"], []).append(slot)
        notes.append("filament %d: %s -> Bambu %s %s %s (code %s, dE00 %.1f)"
                     % (slot, colour.upper(), best["line"], best["name"], hexc, best["code"], de))
    for slots in chosen.values():
        if len(slots) > 1:
            notes.append("WARNING filaments %s matched the same spool; their colours will print identical"
                         % ", ".join(map(str, slots)))
    return out, notes


def render_model_settings(objects, tpl, count, plate_overrides, kept, keep=None):
    out = ['<?xml version="1.0" encoding="UTF-8"?>', "<config>"]
    md = lambda k, v, ind: '%s<metadata key=%s value=%s/>' % (ind, quoteattr(k), quoteattr(str(v)))
    for o in objects:
        out.append('  <object id="%d">' % o["id"])
        out.append(md("name", o["name"], "    "))
        out.append(md("extruder", o["filament"], "    "))
        out += [md(k, v, "    ") for k, v in o["settings"].items()]
        out.append('    <metadata face_count="%d"/>' % sum(p["mesh"].nf for p in o["parts"] if p["subtype"] == "normal_part"))
        for i, p in enumerate(o["parts"]):
            el = p.get("el")
            out.append('    <part id="%d" subtype="%s">' % (p["id"], p["subtype"]))
            out.append(md("name", p["name"], "      "))
            if el is not None:
                # reused template part: its own matrix / reload-source metadata (mesh_shared: meshes are not shared here)
                out += [md(m.get("key"), m.get("value"), "      ") for m in el.findall("metadata")
                        if m.get("key") in PART_META_KEYS and m.get("key") not in ("name", "extruder", "mesh_shared")]
            else:
                out.append(md("matrix", IDENTITY4, "      "))
                if p["source"]:
                    out.append(md("source_file", p["source"], "      "))
                    out.append(md("source_object_id", 0, "      "))
                    out.append(md("source_volume_id", i, "      "))
                    for axis, c in zip("xyz", o["center"]):
                        out.append(md("source_offset_" + axis, num(c), "      "))
            if p["filament"] is not None:
                out.append(md("extruder", p["filament"], "      "))
            out += [md(k, v, "      ") for k, v in p["settings"].items()]
            stat = el.find("mesh_stat") if el is not None else None
            if el is not None:
                out += ["      " + ET.tostring(c, encoding="unicode").strip() for c in el if c.tag in GEOM_PART_TAGS]
            if stat is not None:
                out.append("      " + ET.tostring(stat, encoding="unicode").strip())
            else:
                out.append('      <mesh_stat face_count="%d" edges_fixed="0" degenerate_facets="0" facets_removed="0" '
                           'facets_reversed="0" backwards_edges="0"/>' % p["mesh"].nf)
            out.append("    </part>")
        out.append("  </object>")
    # Every plate starts from the template's plate 1 settings (filament map, map mode, per-plate overrides),
    # without its name; thumbnail references come from the template's plate N when those files are still in the
    # package (Bambu regenerates thumbnails on slicing); then the spec's plate overrides apply.
    tpl_plates = {p["index"]: p["metadata"] for p in tpl.plates()}
    first = tpl_plates.get(min(tpl_plates)) if tpl_plates else {}
    base = {k: v for k, v in first.items() if not k.endswith("_file") and k not in ("plater_id", "plater_name")}
    if keep:
        for k in ("filament_maps", "filament_volume_maps"):
            if k in base:
                values = base[k].split()
                base[k] = " ".join(values[i - 1] for i in keep if i <= len(values))
    for n in range(1, count + 1):
        meta = {"plater_name": ""}
        meta.update(base)
        meta.update({k: v for k, v in tpl_plates.get(n, {}).items() if k.endswith("_file")})
        meta.update(plate_overrides[n - 1])
        maps, vols = meta.get("filament_maps"), meta.get("filament_volume_maps")
        if maps is not None and (vols is None or len(vols.split()) != len(maps.split())):
            meta["filament_volume_maps"] = " ".join("0" for _ in maps.split())
        out.append("  <plate>")
        out.append(md("plater_id", n, "    "))
        for key, value in meta.items():
            if key in ("gcode_file", "plater_id") or (key.endswith("_file") and value and value not in kept):
                continue
            out.append(md(key, value, "    "))
        for i, o in enumerate(objects):
            if o["plate"] == n:
                out += ["    <model_instance>", md("object_id", o["id"], "      "), md("instance_id", 0, "      "),
                        md("identify_id", 100 * (i + 1), "      "), "    </model_instance>"]
        out.append("  </plate>")
    out.append("  <assemble>")
    out += ['   <assemble_item object_id="%d" instance_id="0" transform="%s" offset="0 0 0" />' % (o["id"], item_transform(o))
            for o in objects]
    out += ["  </assemble>", "</config>", ""]
    return "\n".join(out)


# ---------------------------------------------------------------- verify
def verify(path, strict=False, allow_overlap=False, trusted=frozenset(), stale_profiles=frozenset()):
    """strict (used by build): mesh defects, bounding-box+brim overlaps and variable layer height Bambu would ignore
    are errors. Otherwise warnings: Bambu repairs common mesh defects on load, and hand-arranged plates may nest
    shapes whose bounding boxes overlap. trusted: part ids whose meshes build copied unchanged from the template
    (their defects stay warnings); stale_profiles: object numbers whose layer profile Bambu already ignored in the
    template (kept as saved, warnings)."""
    errors, warnings, info = [], [], []
    z = zipfile.ZipFile(path)
    if z.testzip() is not None:
        return {"errors": ["corrupt zip member %s" % z.testzip()], "warnings": [], "info": []}
    names = set(z.namelist())
    for req in ("[Content_Types].xml", "_rels/.rels", "3D/3dmodel.model",
                "Metadata/model_settings.config", "Metadata/project_settings.config"):
        if req not in names:
            errors.append("missing %s" % req)
    if errors:
        return {"errors": errors, "warnings": warnings, "info": info}
    for n in names:
        if n.endswith((".model", ".rels", ".config", ".xml")) and n != "Metadata/project_settings.config":
            if n.endswith(".config"):
                data = z.read(n)
                if data.lstrip(b"\xef\xbb\xbf \t\r\n")[:1] in (b"{", b"["):
                    try:  # embedded presets (filament_settings_N.config etc.) are JSON
                        json.loads(data.decode("utf-8-sig"))
                    except ValueError as e:
                        errors.append("%s: JSON error %s" % (n, e))
                    continue
            # well-formedness only: expat builds no tree, so large mesh files cost no memory
            parser = xml.parsers.expat.ParserCreate()
            try:
                with z.open(n) as fh:
                    parser.ParseFile(fh)
            except xml.parsers.expat.ExpatError as e:
                errors.append("%s: XML error %s" % (n, e))
    for n in [x for x in names if x.endswith(".rels")]:
        for r in ET.fromstring(z.read(n)):
            target = (r.get("Target") or "").lstrip("/")
            if target and target not in names:  # Bambu itself links plate G-code it did not package
                warnings.append("%s points to missing %s" % (n, target))
    if errors:
        return {"errors": errors, "warnings": warnings, "info": info}
    proj = open_project(path)
    if "BambuStudio:3mfVersion" not in {m.get("name") for m in proj.model.findall("m:metadata", NS)}:
        errors.append("3dmodel.model lacks BambuStudio:3mfVersion metadata (Bambu would treat it as plain geometry)")
    saved_by = project_version(proj)
    vw = version_warning(saved_by, "This project")
    if vw:
        warnings.append(vw)
    settings = proj.settings
    ms_objects = {o.get("id"): o for o in proj.model_settings.findall("object")}
    build_ids = [i.get("objectid") for i in proj.model.find("m:build", NS).findall("m:item", NS)]
    if set(ms_objects) != set(build_ids):
        errors.append("model_settings objects %s != build items %s" % (sorted(ms_objects), sorted(build_ids)))
    plates = proj.plates()
    count = len(plates)
    if [p["index"] for p in plates] != list(range(1, count + 1)):
        errors.append("plater_id values %s are not 1..%d" % ([p["index"] for p in plates], count))
    if count > max_plates():
        errors.append("%d plates; Bambu Studio allows at most %d" % (count, max_plates()))
    seen = {}
    for p in plates:
        for oid in p["object_ids"]:
            if oid in seen:
                errors.append("object %s is on plates %d and %d" % (oid, seen[oid], p["index"]))
            seen[oid] = p["index"]
    if not set(build_ids) <= set(seen):
        errors.append("objects not on any plate: %s" % sorted(set(build_ids) - set(seen)))
    if "Metadata/filament_sequence.json" in names:
        fs = json.loads(z.read("Metadata/filament_sequence.json"))
        missing = ["plate_%d" % p["index"] for p in plates if "plate_%d" % p["index"] not in fs]
        if missing:
            warnings.append("filament_sequence.json has no entry for %s" % ", ".join(missing))
    # assemble_item transforms are the separate "assemble view" layout, not the plate position: not checked.
    bed = bed_bounds(settings)
    footprints = {}
    num_of, ex = proj.object_index(), proj.extras()
    for o in proj.objects():
        label = "%s (id %s)" % (o["name"], o["id"])
        plate = seen.get(o["id"], 1)
        part_ids = {p.get("id") for p in ms_objects.get(o["id"], ET.Element("x")).findall("part")}
        normal = [p for p in o["parts"] if p["subtype"] == "normal_part"]
        if not normal:
            errors.append("%s: no normal_part" % label)
            continue
        for p in o["parts"]:
            if part_ids and p["id"] not in part_ids:
                errors.append("%s: component %s has no <part> in model_settings" % (label, p["id"]))
            bad = p["mesh"].problems()
            if bad:
                hard = strict and p["subtype"] == "normal_part" and p["id"] not in trusted
                (errors if hard else warnings).append("%s / part %s: %s%s" % (
                    label, p["id"], "; ".join(bad),
                    TRUSTED_DEFECT if p["id"] in trusted else ""))
            for k, v in part_settings_only(p["settings"]).items():
                check_setting(label + " / part " + p["id"], k, v, settings, errors)
        for k, v in object_settings_only(o["settings"]).items():
            check_setting(label, k, v, settings, errors)
        n_fil = max(len(settings.get("filament_settings_id", [])), 1)
        # objects need a real slot; parts may use 0 = inherit the object's filament (Bambu writes it on modifiers)
        for lab, ext, lowest in [(label, o["settings"].get("extruder"), 1)] + \
                [("%s / part %s" % (label, p["id"]), p["settings"].get("extruder"), 0) for p in o["parts"]]:
            if ext is not None and not (ext.isdigit() and lowest <= int(ext) <= n_fil):
                errors.append("%s: filament (extruder) %r outside the project's 1..%d" % (lab, ext, n_fil))
        lo = [min(p["mesh"].bounds()[0][i] for p in normal) for i in range(3)]
        hi = [max(p["mesh"].bounds()[1][i] for p in normal) for i in range(3)]
        if abs(lo[2]) > 1e-3:
            errors.append("%s: lowest point at Z=%.3f, expected 0 (on the bed)" % (label, lo[2]))
        margin = brim_margin(object_settings_only(o["settings"]), settings)
        ox, oy = plate_origin(plate, max(count, 1), settings) if bed else (0.0, 0.0)
        body = (lo[0] - ox, lo[1] - oy, hi[0] - ox, hi[1] - oy)
        # Bambu clips brims to the printable area (Brim.cpp), so only the object itself must fit the bed
        if bed and (body[0] < bed[0] - BED_TOL or body[1] < bed[1] - BED_TOL or body[2] > bed[2] + BED_TOL or
                    body[3] > bed[3] + BED_TOL):
            errors.append("%s: footprint %s leaves plate %d's bed %s"
                          % (label, tuple(round(c, 2) for c in body), plate, bed))
        fp = (body[0] - margin, body[1] - margin, body[2] + margin, body[3] + margin)
        for other_label, ofp in footprints.get(plate, []):
            if fp[0] < ofp[2] and ofp[0] < fp[2] and fp[1] < ofp[3] and ofp[1] < fp[3]:
                (errors if strict and not allow_overlap else warnings).append(
                    "%s overlaps %s on plate %d (bounding boxes incl. brims)" % (label, other_label, plate))
        footprints.setdefault(plate, []).append((label, fp))
        line = ("plate %d: %s: %d part(s), size %.2f x %.2f x %.2f mm at (%.1f, %.1f), volume %.1f mm3"
                % (plate, label, len(o["parts"]), hi[0] - lo[0], hi[1] - lo[1], hi[2] - lo[2],
                   (lo[0] + hi[0]) / 2 - ox, (lo[1] + hi[1]) / 2 - oy, sum(p["mesh"].volume() for p in normal)))
        profile = ex["layer_profile"].get(num_of[o["id"]])
        if profile is not None:
            summary, probs = layer_summary(profile, slicing_params(settings, object_settings_only(o["settings"]),
                                                                   hi[2] - lo[2]))
            if probs:
                stale = num_of[o["id"]] in stale_profiles
                (errors if strict and not stale else warnings).append("%s: variable layer height %s%s" % (
                    label, summary, " (already so in the template)" if stale else ""))
            else:
                line += ", variable layer height: " + summary
        info.append(line)
    # SVG emboss parts name their SVG source in the package; without it Bambu cannot edit them as SVG
    for oid, oel in ms_objects.items():
        for c in oel.iter("BambuStudioShape"):
            ref = (c.get("filepath3mf") or "").lstrip("/")
            if ref and ref not in names:
                (errors if strict else warnings).append(
                    "object %s: SVG emboss source %s is missing from the package" % (oid, ref))
    # object-/plate-bound files must point at objects and plates that exist (a blind copy would not)
    n_obj = len(proj.object_index())
    for key, fname in (("brim_ears", BRIM_FILE), ("layer_profile", PROFILE_FILE), ("layer_ranges", RANGES_FILE),
                       ("cut", CUT_FILE)):
        bad = sorted(n for n in ex[key] if not 1 <= n <= n_obj)
        if bad:
            errors.append("%s refers to object number(s) %s, but the project has %d object(s)" % (fname, bad, n_obj))
    bad = sorted(n for n in ex["custom_gcode"] if not 1 <= n <= max(count, 1))
    if bad:
        errors.append("%s refers to plate(s) %s, but the project has %d plate(s)" % (GCODE_FILE, bad, count))
    info.sort(key=lambda s: int(s.split()[1].rstrip(":")))
    return {"errors": errors, "warnings": warnings, "info": info, "version": saved_by}


def check_setting(label, key, value, project, errors):
    if key not in project:
        errors.append("%s: unknown setting %s" % (label, key))
        return
    tv = project[key]
    if isinstance(tv, list) and len(value.split(",")) != len(tv):
        errors.append("%s: %s has %d values, the printer profile needs %d" % (label, key, len(value.split(",")), len(tv)))
    opt = OPTIONS.get(key, {})
    if opt.get("group") in ("filament", "printer"):
        errors.append("%s: %s is a %s setting and is ignored per object" % (label, key, opt["group"]))
    if "enum" in opt:
        for v in value.split(","):
            if v not in opt["enum"]:
                errors.append("%s: %s=%r not in %s" % (label, key, v, opt["enum"]))


# ---------------------------------------------------------------- inspect / extract
SUMMARY_KEYS = ["printer_settings_id", "print_settings_id", "filament_settings_id", "filament_colour", "nozzle_diameter",
                "layer_height",
                "wall_loops", "sparse_infill_density", "sparse_infill_pattern", "top_shell_layers", "bottom_shell_layers",
                "enable_support", "support_type", "brim_type", "brim_width", "nozzle_temperature", "fan_min_speed",
                "fan_max_speed", "filament_flow_ratio", "curr_bed_type", "printable_area", "different_settings_to_system"]


def inspect(path):
    proj = open_project(path)
    plates = proj.plates()
    plate_of = proj.plate_of()
    count = max(len(plates), 1)
    data = {"file": path, "project_settings": {k: proj.settings[k] for k in SUMMARY_KEYS if k in proj.settings},
            "plates": [{"plate": p["index"], "name": p["metadata"].get("plater_name", ""),
                        "settings": {k: v for k, v in p["metadata"].items()
                                     if not k.endswith("_file") and k not in ("plater_id", "plater_name")},
                        "object_ids": p["object_ids"]} for p in plates],
            "objects": []}
    num_of = proj.object_index()
    ex = proj.extras()
    for o in proj.objects():
        plate = plate_of.get(o["id"], 1)
        ox, oy = plate_origin(plate, count, proj.settings) if bed_bounds(proj.settings) else (0.0, 0.0)
        num = num_of[o["id"]]
        bound, layers = {}, None
        if num in ex["brim_ears"]:
            bound["brim_ears"] = len(ex["brim_ears"][num])
        if num in ex["layer_profile"]:
            normal = [p["mesh"] for p in o["parts"] if p["subtype"] == "normal_part"]
            height = max(m.bounds()[1][2] for m in normal) - min(m.bounds()[0][2] for m in normal)
            bound["variable_layer_height"] = layer_summary(
                ex["layer_profile"][num], slicing_params(proj.settings, object_settings_only(o["settings"]), height))[0]
            layers = [list(p) for p in parse_profile(ex["layer_profile"][num])]
        if num in ex["layer_ranges"]:
            bound["height_range_modifiers"] = len(ex["layer_ranges"][num].findall("range"))
        if num in ex["cut"]:
            bound["cut_data"] = True
        if o["id"] in ex["unknown_object_tags"]:
            bound["unknown_model_settings"] = ex["unknown_object_tags"][o["id"]]
        data["objects"].append({
            "id": o["id"], "number": num, "name": o["name"], "plate": plate,
            "filament": int(o["settings"].get("extruder", 1)),
            "position": [round(o["transform"][9] - ox, 3), round(o["transform"][10] - oy, 3), round(o["transform"][11], 3)],
            "settings": object_settings_only(o["settings"]), "bound": bound, "layer_profile": layers,
            "parts": [{"id": p["id"], "subtype": p["subtype"], "name": p["name"], "triangles": p["mesh"].nf,
                       "filament": int(p["settings"]["extruder"]) if "extruder" in p["settings"] else None,
                       "bounds": [[round(c - off, 3) for c, off in zip(b, (ox, oy, 0.0))] for b in p["mesh"].bounds()],
                       "per_triangle_data": p["mesh"].tri_data,
                       "paint_filaments": paint_filaments(p["mesh"]),
                       "settings": part_settings_only(p["settings"])} for p in o["parts"]]})
    painted = project_triangle_data(proj)
    data["per_triangle_data"] = painted["total"] if painted else {}
    data["holds"] = template_summary(proj)
    data["never_carried"] = [t for _, t in package_losses(proj)]
    return data


# Warnings shown wherever painting would be dropped; agents must pass them on to the user.
PAINT_LOSS_EXTRACT = ("%d extracted part(s) carried %s. These STLs hold geometry only, so it is lost from them. To edit "
                      "the project and keep it, use `extract --spec` and `build`: painting is re-attached to parts "
                      "whose geometry is unchanged. Tell the user before relying on these STLs.")


def project_triangle_data(proj):
    """Per-triangle data over all parts: {'total', 'paint', 'hints', 'paint_objects'} or None when there is none."""
    total, paint_objects = {}, 0
    for o in proj.objects():
        hit = False
        for p in o["parts"]:
            for k, n in p["mesh"].tri_data.items():
                total[k] = total.get(k, 0) + n
                hit = hit or k not in TRIANGLE_HINT_ATTRS
        paint_objects += hit
    if not total:
        return None
    paint, hints = split_triangle_data(total)
    return {"total": total, "paint": paint, "hints": hints, "paint_objects": paint_objects}


def extract(path, out_dir, frame, include_modifiers, only_plate=None):
    proj = open_project(path)
    plate_of = proj.plate_of()
    count = max(len(proj.plates()), 1)
    os.makedirs(out_dir, exist_ok=True)
    written, lost, lost_parts, hints = [], {}, 0, {}
    for o in proj.objects():
        plate = plate_of.get(o["id"], 1)
        if only_plate is not None and plate != only_plate:
            continue
        ox, oy = plate_origin(plate, count, proj.settings) if bed_bounds(proj.settings) else (0.0, 0.0)
        for p in o["parts"]:
            if p["subtype"] != "normal_part" and not include_modifiers:
                continue
            mesh = p["mesh"].moved(-ox, -oy, 0.0)  # plate frame: as placed on its own plate's bed
            if frame == "source":
                s = p["settings"]
                if all("source_offset_" + a in s for a in "xyz"):
                    mesh = p["raw"].transformed(p["ct"]).moved(*(float(s["source_offset_" + a]) for a in "xyz"))
                else:
                    mesh = p["raw"].transformed(p["ct"])
            stem = (p["name"] or o["name"]).rsplit(".", 1)[0] if p["subtype"] == "normal_part" else \
                "%s - %s" % (o["name"].rsplit(".", 1)[0], p["name"] or p["subtype"])
            safe = "".join(c if c.isalnum() or c in " ._-()" else "_" for c in stem).strip() or "object_%s" % o["id"]
            dest = os.path.join(out_dir, safe + ".stl")
            k = 2
            while dest in written:
                dest = os.path.join(out_dir, "%s_%d.stl" % (safe, k))
                k += 1
            write_stl(dest, mesh)
            written.append(dest)
            note = ""
            paint, hint = split_triangle_data(mesh.tri_data)
            for k, n in hint.items():
                hints[k] = hints.get(k, 0) + n
            if paint:
                lost_parts += 1
                for k, n in paint.items():
                    lost[k] = lost.get(k, 0) + n
                note = "  WARNING: loses " + triangle_data_text(paint)
            print("%s  [plate %d, %s, %d triangles, closed=%s, volume %.1f mm3]%s"
                  % (dest, plate, p["subtype"], mesh.nf, not mesh.problems(), mesh.volume(), note))
    if only_plate is not None and not written:
        raise Fail("no objects on plate %d" % only_plate)
    if lost:
        print("WARNING " + PAINT_LOSS_EXTRACT % (lost_parts, triangle_data_text(lost)))
    if hints:
        print("note: %s are not carried by STL either; they are Bambu-generated hints, not user painting."
              % triangle_data_text(hints))
    return written


# ---------------------------------------------------------------- selftest
KNOWN_SUBTYPES = {"normal_part", "modifier_part", "negative_part", "support_blocker", "support_enforcer"}
PART_META_KEYS = {"name", "extruder", "matrix", "source_file", "source_object_id", "source_volume_id",
                  "source_offset_x", "source_offset_y", "source_offset_z", "mesh_shared"}
ROUNDTRIP_TOL = 1e-3  # mm; STLs are float32


def make_spec(path, out_dir, output=None):
    """`extract --spec`: STLs for every part (plate frame) plus a spec.json that rebuilds the project with every
    setting the skill can carry, 'source' links for re-attaching painting/brim ears/layer data, and 'drop' entries
    for what it can never carry. Returns (spec_path, warnings)."""
    proj = open_project(path)
    settings = proj.settings
    plates = proj.plates()
    count = max(len(plates), 1)
    plate_of = proj.plate_of()
    num_of = proj.object_index()
    ex = proj.extras()
    os.makedirs(out_dir, exist_ok=True)
    inv = {v: k for k, v in PLATE_KEYS.items()}
    warnings = []
    spec = {"template": os.path.abspath(path),
            "output": output or os.path.splitext(os.path.basename(path))[0] + " (edited).3mf",
            "plates": [], "objects": []}
    for p in plates:
        d = {"source_plate": p["index"]}
        for k, v in p["metadata"].items():
            if k in inv:
                key = inv[k]
                d[key] = (v == "true") if key in ("locked", "spiral_mode") else \
                    [int(x) for x in v.split()] if key == "filament_maps" else v
        spec["plates"].append(d)
    done, defective = set(), []
    for o in proj.objects():
        num = num_of[o["id"]]
        if num in done:
            warnings.append("object %d %r has several instances; the spec holds one (copy its entry for more; "
                            "instances become separate objects)" % (num, o["name"]))
            continue
        done.add(num)
        if any(p["mesh"].problems() for p in o["parts"]):
            defective.append("%d %r" % (num, o["name"]))
        drop = []

        def accepted(meta, where, prefix):
            out = {}
            for k, v in meta.items():
                value = v.split(",") if isinstance(settings.get(k), list) else v
                try:
                    check_key(k, format_value(k, value, settings.get(k)), settings, "object", [])
                    out[k] = value
                except Fail as e:
                    drop.append(prefix + k)
                    warnings.append("NOT CARRIED: %s setting %s = %s (%s)" % (where, k, v, e))
            return out

        plate = plate_of.get(o["id"], 1)
        ox, oy = plate_origin(plate, count, settings)
        safe = "".join(c if c.isalnum() or c in "._-" else "_" for c in o["name"].rsplit(".", 1)[0])[:40]
        parts, mods = [], []
        for j, p in enumerate(o["parts"]):
            fn = "%03d_%s_%d.stl" % (num, safe, j)
            write_stl(os.path.join(out_dir, fn), p["mesh"].moved(-ox, -oy, 0.0))
            entry = {"stl": fn, "name": p["name"]}
            s = accepted(part_settings_only(p["settings"]), "%r part %r" % (o["name"], p["name"]), "part_setting:")
            if s:
                entry["settings"] = s
            if p["settings"].get("extruder") not in (None, "0"):
                entry["filament"] = int(p["settings"]["extruder"])
            if p["subtype"] == "normal_part":
                parts.append(entry)
            else:
                entry["type"] = p["subtype"]
                mods.append(entry)
        if any("pid" in p["mesh"].tri_data for p in o["parts"]):
            drop.append("material_assignment")
            warnings.append("NOT CARRIED: %r %s" % (o["name"], CARRY_LABELS["material_assignment"]))
        for tag in ex["unknown_object_tags"].get(o["id"], []):
            drop.append("unknown:" + tag)
            warnings.append("NOT CARRIED: %r model_settings <%s> (unknown to this script)" % (o["name"], tag))
        normal = [p for p in o["parts"] if p["subtype"] == "normal_part"]
        lo = [min(p["mesh"].bounds()[0][i] for p in normal) for i in range(3)]
        hi = [max(p["mesh"].bounds()[1][i] for p in normal) for i in range(3)]
        entry = {"name": o["name"], "source": {"object": num}, "plate": plate,
                 "position": [round((lo[0] + hi[0]) / 2 - ox, 6), round((lo[1] + hi[1]) / 2 - oy, 6)],
                 "filament": int(o["settings"].get("extruder", 1) or 1), "parts": parts}
        if mods:
            entry["modifiers"] = mods
        s = accepted(object_settings_only(o["settings"]), repr(o["name"]), "setting:")
        if s:
            entry["settings"] = s
        if drop:
            entry["drop"] = drop
        spec["objects"].append(entry)
    if defective:
        warnings.append("%d object(s) have mesh defects Bambu repairs on load (%s%s). build keeps the template's mesh "
                        "while their STLs are unchanged; an edited version must be repaired first."
                        % (len(defective), ", ".join(defective[:5]), ", ..." if len(defective) > 5 else ""))
    pkg = package_losses(proj)
    if pkg:
        spec["drop"] = [t for t, _ in pkg]
        warnings += ["NOT CARRIED: " + text for _, text in pkg]
    if any("overlaps" in w for w in verify(path)["warnings"]):
        spec["allow_overlap"] = True
    spec_path = os.path.join(out_dir, "spec.json")
    with open(spec_path, "w") as fh:
        json.dump(spec, fh, indent=1)
    return spec_path, warnings


def world_points(t, pts):
    return [(x * t[0] + y * t[3] + z * t[6] + t[9], x * t[1] + y * t[4] + z * t[7] + t[10],
             x * t[2] + y * t[5] + z * t[8] + t[11]) for x, y, z, _, _ in pts]


def roundtrip(path, workdir):
    """`extract --spec` a Bambu-saved project, rebuild it with the project itself as the template, compare plates,
    world positions of every part, settings, filament slots, and every carried item (painting per triangle, brim
    ears in world space, layer profiles/ranges, cut data, colour changes). Returns (failures, notes, stats)."""
    fails, notes = [], []
    proj = open_project(path)
    plates = proj.plates()
    plate_of = proj.plate_of()
    num_of = proj.object_index()
    ex = proj.extras()
    spec_path, warns = make_spec(path, workdir, output=os.path.join(workdir, "rebuilt.3mf"))
    for w in warns:
        (fails if " setting " in w and w.startswith("NOT CARRIED") else notes).append(w)
    spec = load_json(spec_path)
    by_num = {}
    for o in proj.objects():
        by_num.setdefault(num_of[o["id"]], o)
    originals = [by_num[e["source"]["object"]] for e in spec["objects"]]
    stats = {"plates": len(plates), "objects": len(originals), "worst_mm": 0.0}
    if not originals:
        notes.append("no objects to round-trip")
        return fails, notes, stats
    try:
        out, report = build(spec_path)
    except Fail as e:
        fails.append("rebuild failed: %s" % e)
        return fails, notes, stats
    stats["carried"] = report.get("carried", [])
    rebuilt = open_project(out)
    r_plate_of = rebuilt.plate_of()
    r_plates = rebuilt.plates()
    r_num = rebuilt.object_index()
    rex = rebuilt.extras()
    if len(r_plates) != len(plates):
        fails.append("plate count %d -> %d" % (len(plates), len(r_plates)))
    for a, b in zip(originals, rebuilt.objects()):
        na, nb = num_of[a["id"]], r_num[b["id"]]
        label = "%s (object %d)" % (a["name"], na)
        if plate_of.get(a["id"], 1) != r_plate_of.get(b["id"]):
            fails.append("%s: plate %s -> %s" % (label, plate_of.get(a["id"], 1), r_plate_of.get(b["id"])))
        if object_settings_only(a["settings"]) != object_settings_only(b["settings"]):
            fails.append("%s: object settings differ: %s vs %s" % (label, object_settings_only(a["settings"]),
                                                                   object_settings_only(b["settings"])))
        if a["settings"].get("extruder", "1") != b["settings"].get("extruder", "1"):
            fails.append("%s: filament %s -> %s" % (label, a["settings"].get("extruder"), b["settings"].get("extruder")))
        pa_by = dict(zip(class_rank(a["parts"]), a["parts"]))
        pb_by = dict(zip(class_rank(b["parts"]), b["parts"]))
        if set(pa_by) != set(pb_by):
            fails.append("%s: parts %d -> %d" % (label, len(a["parts"]), len(b["parts"])))
            continue
        for key, pa in pa_by.items():
            pb = pb_by[key]
            dev = max(abs(x - y) for x, y in zip(pa["mesh"].bounds()[0] + pa["mesh"].bounds()[1],
                                                  pb["mesh"].bounds()[0] + pb["mesh"].bounds()[1]))
            stats["worst_mm"] = max(stats["worst_mm"], dev)
            if dev > ROUNDTRIP_TOL:
                fails.append("%s / part %s: moved %.4f mm in world coordinates" % (label, pa["name"], dev))
            if pa["subtype"] != pb["subtype"]:
                fails.append("%s / part %s: subtype %s -> %s" % (label, pa["name"], pa["subtype"], pb["subtype"]))
            if part_settings_only(pa["settings"]) != part_settings_only(pb["settings"]):
                fails.append("%s / part %s: part settings differ" % (label, pa["name"]))
            if pa["settings"].get("extruder", "0") != pb["settings"].get("extruder", "0"):
                fails.append("%s / part %s: filament %s -> %s" % (label, pa["name"], pa["settings"].get("extruder"),
                                                                   pb["settings"].get("extruder")))
            ta = [{k: v for k, v in t.items() if k not in NO_CARRY_ATTRS} for t in (pa["mesh"].tri_attrs or [])]
            tb = pb["mesh"].tri_attrs or []
            if any(ta) and ta != tb:
                fails.append("%s / part %s: per-triangle data (painting) not carried identically" % (label, pa["name"]))
            ga = [(c.tag, dict(c.attrib)) for c in (pa["el"] if pa["el"] is not None else []) if c.tag in GEOM_PART_TAGS]
            gb = [(c.tag, dict(c.attrib)) for c in (pb["el"] if pb["el"] is not None else []) if c.tag in GEOM_PART_TAGS]
            if ga != gb:
                fails.append("%s / part %s: editable text/SVG data not carried identically" % (label, pa["name"]))
        if na in ex["brim_ears"]:
            pa_pts, pb_pts = ex["brim_ears"][na], rex["brim_ears"].get(nb, [])
            wa, wb = world_points(a["transform"], pa_pts), world_points(b["transform"], pb_pts)
            n_norm = sum(1 for k in pb_by if k[0] == 0)
            vmap = {i: (r if c == 0 else n_norm + r) for i, (c, r) in enumerate(class_rank(a["parts"]))}
            if len(wa) != len(wb) or any(max(abs(x - y) for x, y in zip(p, q)) > ROUNDTRIP_TOL for p, q in zip(wa, wb)) \
                    or any(abs(p[3] - q[3]) > 1e-4 or (vmap.get(int(p[4]), -1) if p[4] >= 0 else -1) != int(q[4])
                           for p, q in zip(pa_pts, pb_pts)):
                fails.append("%s: brim ears not carried identically" % label)
        if ex["layer_profile"].get(na) != rex["layer_profile"].get(nb):
            fails.append("%s: variable layer height not carried" % label)
        for key, what in (("layer_ranges", "height-range modifiers"), ("cut", "cut data")):
            ea, eb = ex[key].get(na), rex[key].get(nb)
            strip = lambda e: None if e is None else [(c.tag, {k: v for k, v in c.attrib.items() if k != "volume_id"})
                                                      for c in e.iter() if c is not e]
            if strip(ea) != strip(eb):
                fails.append("%s: %s not carried" % (label, what))
    for n, el in ex["custom_gcode"].items():
        got = rex["custom_gcode"].get(n)
        layers = lambda e: [dict(l.attrib) for l in e.findall("layer")] if e is not None else None
        if layers(el) != layers(got):
            fails.append("plate %d: colour changes / pauses not carried" % n)
    first = plates[0]["metadata"] if plates else {}
    for pa, pb in zip(plates, r_plates):
        for mkey in PLATE_KEYS.values():
            va, vb = pa["metadata"].get(mkey), pb["metadata"].get(mkey)
            if va != vb and not (va is None and (vb is None or vb == first.get(mkey) or mkey == "plater_name")):
                fails.append("plate %d: %s %r -> %r" % (pa["index"], mkey, va, vb))
    return fails, notes, stats


def selftest(paths, keep=None, record=False):
    """Check the skill's format model against projects saved by the user's Bambu Studio. Returns exit code."""
    import shutil
    import tempfile
    form = fmt()
    all_ok, passed_versions = True, set()
    for path in paths:
        fails, notes = [], []
        proj = open_project(path)
        ver = project_version(proj)
        print("=== %s  (saved by Bambu Studio %s; newest tested %s)" % (path, version_str(ver), version_str(newest_tested())))
        rep = verify(path)
        fails += ["Bambu-saved file fails verify: " + e for e in rep["errors"]]
        meta = {m.get("name"): (m.text or "") for m in proj.model.findall("m:metadata", NS)}
        if meta.get("BambuStudio:3mfVersion") != str(form["constants"]["bbs_3mf_version"]):
            fails.append("BambuStudio:3mfVersion is %r, the skill writes %r: the container format version changed"
                         % (meta.get("BambuStudio:3mfVersion"), form["constants"]["bbs_3mf_version"]))
        loader_keys = set(form["plate_keys"])
        for p in proj.plates():
            new = sorted(k for k in p["metadata"] if k not in loader_keys)
            if new:
                fails.append("plate %d has keys Bambu's loader did not read at catalog time: %s (run update-catalog)"
                             % (p["index"], new))
        gone = sorted(v for v in PLATE_KEYS.values() if v not in loader_keys)
        if gone:
            fails.append("plate keys the spec can set are no longer read by Bambu's loader: %s" % gone)
        for o in proj.objects():
            for p in o["parts"]:
                if p["subtype"] not in KNOWN_SUBTYPES:
                    fails.append("%s: unknown part subtype %r" % (o["name"], p["subtype"]))
                odd = sorted(k for k in p["settings"] if k not in PART_META_KEYS and k not in proj.settings)
                if odd:
                    notes.append("%s / part %s: metadata keys unknown to the project settings: %s" % (o["name"], p["id"], odd))
        workdir = tempfile.mkdtemp(prefix="bambu3mf-selftest-")
        try:
            rt_fails, rt_notes, stats = roundtrip(path, workdir)
        finally:
            if keep:
                dest = os.path.join(keep, re.sub(r"[^A-Za-z0-9_.-]", "_", os.path.basename(path)))
                shutil.rmtree(dest, ignore_errors=True)
                shutil.copytree(workdir, dest)
            shutil.rmtree(workdir, ignore_errors=True)
        fails += rt_fails + adaptive_reference_check(path, proj)
        notes += rt_notes
        print("  round trip: %d plate(s), %d object(s) rebuilt, worst part deviation %.1e mm"
              % (stats["plates"], stats["objects"], stats["worst_mm"]))
        for c in stats.get("carried", []):
            print("  carried: " + c)
        for n in notes:
            print("  note: " + n)
        for f in fails[:40]:
            print("  FAIL " + f)
        if len(fails) > 40:
            print("  ... %d more failures" % (len(fails) - 40))
        print("  " + ("PASS" if not fails else "FAIL (%d)" % len(fails)))
        all_ok = all_ok and not fails
        if not fails and ver:
            passed_versions.add(version_str(ver))
    if record and passed_versions:
        tested = sorted(set(form.get("tested_versions", [])) | passed_versions, key=parse_version)
        if tested != form.get("tested_versions"):
            form["tested_versions"] = tested
            save_json(FORMAT_PATH, form)
            print("recorded tested Bambu Studio versions: %s" % ", ".join(tested))
    return 0 if all_ok else 1


def adaptive_reference_check(path, proj):
    """Acceptance check of the adaptive-layer port: when manifest.json beside the file lists it with
    "adaptive_reference": {"objects": [N, ...], "quality": q[, "smooth": {...}]} (profiles Bambu's Adaptive button
    made on those objects), regenerate them and compare point by point (Bambu computes in float32)."""
    man = os.path.join(os.path.dirname(os.path.abspath(path)), "manifest.json")
    entries = load_json(man) if os.path.exists(man) else []
    ref = next((e.get("adaptive_reference") for e in entries if isinstance(e, dict)
                and e.get("file") == os.path.basename(path)), None)
    if not ref:
        return []
    fails, ex, num_of = [], proj.extras(), proj.object_index()
    by_num = {}
    for o in proj.objects():
        by_num.setdefault(num_of[o["id"]], o)
    for n in ref["objects"]:
        o, saved = by_num.get(n), ex["layer_profile"].get(n)
        if o is None or saved is None:
            fails.append("adaptive reference: object %d has no variable layer height" % n)
            continue
        normal = [p["mesh"] for p in o["parts"] if p["subtype"] == "normal_part"]
        z0 = min(m.bounds()[0][2] for m in normal)
        sp = slicing_params(proj.settings, object_settings_only(o["settings"]),
                            max(m.bounds()[1][2] for m in normal) - z0)
        got = adaptive_profile(normal, z0, sp, ref["quality"])
        if "smooth" in ref:
            got = smooth_profile(got, sp, ref["smooth"].get("radius", 5), ref["smooth"].get("keep_min", False))
        want = parse_profile(saved)
        dev = max((max(abs(a[0] - b[0]), abs(a[1] - b[1])) for a, b in zip(got, want)), default=0.0)
        if len(got) != len(want) or dev > 1e-4:
            fails.append("adaptive reference: object %d: %d points vs Bambu's %d, worst deviation %.1e mm"
                         % (n, len(got), len(want), dev))
        else:
            print("  adaptive layer heights: object %d matches Bambu (%d points, worst %.1e mm)" % (n, len(got), dev))
    return fails


# ---------------------------------------------------------------- update-catalog
BAMBU_REPO = "bambulab/BambuStudio"
BAMBU_SOURCES = {
    "PrintConfig.cpp": "src/libslic3r/PrintConfig.cpp",
    "Preset.cpp": "src/libslic3r/Preset.cpp",
    "bbs_3mf.cpp": "src/libslic3r/Format/bbs_3mf.cpp",
    "PartPlate.cpp": "src/slic3r/GUI/PartPlate.cpp",
    "PartPlate.hpp": "src/slic3r/GUI/PartPlate.hpp",
    "Plater.cpp": "src/slic3r/GUI/Plater.cpp",
    "3DBed.cpp": "src/slic3r/GUI/3DBed.cpp",
    "Brim.cpp": "src/libslic3r/Brim.cpp",
    "Slicing.cpp": "src/libslic3r/Slicing.cpp",
    "Slicing.hpp": "src/libslic3r/Slicing.hpp",
    "SlicingAdaptive.cpp": "src/libslic3r/SlicingAdaptive.cpp",
    "PrintObject.cpp": "src/libslic3r/PrintObject.cpp",
    "PresetBundle.cpp": "src/libslic3r/PresetBundle.cpp",
    "filaments_color_codes.json": "resources/profiles/BBL/filament/filaments_color_codes.json",
}
# string and char literals are kept (so "//" or '"' inside them is not mistaken for a comment), comments dropped
_TOKENS = re.compile(r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])\'|//[^\n]*|/\*.*?\*/', re.S)


def strip_comments(text):
    return _TOKENS.sub(lambda m: m.group(0) if m.group(0)[0] in "\"'" else "", text)


def normalize(text):
    return " ".join(strip_comments(text).split()) if text is not None else None


def fetch_sources(source, ref):
    from urllib.request import Request, urlopen
    out, sha = {}, None
    for name, rel in BAMBU_SOURCES.items():
        if source:
            with open(os.path.join(source, rel), encoding="utf-8", errors="replace") as fh:
                out[name] = fh.read()
        else:
            url = "https://raw.githubusercontent.com/%s/%s/%s" % (BAMBU_REPO, ref, rel)
            out[name] = urlopen(Request(url, headers={"User-Agent": "bambu3mf"}), timeout=60).read().decode("utf-8", "replace")
    if not source:
        try:
            api = "https://api.github.com/repos/%s/commits/%s" % (BAMBU_REPO, ref)
            sha = github_api(api)["sha"]
        except Exception:
            sha = None
    return out, sha


def func_body(text, signature):
    i = text.find(signature)
    if i < 0:
        return None
    j = text.find("{", i)
    depth = 0
    for k in range(j, len(text)):
        depth += {"{": 1, "}": -1}.get(text[k], 0)
        if depth == 0:
            return text[i:k + 1]
    return None


def matching_lines(text, pattern):
    found = [l.strip() for l in strip_comments(text).splitlines() if re.search(pattern, l)]
    return "\n".join(found) if found else None


def generate_options(src):
    """Setting catalog: type and enum values from PrintConfig.cpp, process/filament/printer group from Preset.cpp."""
    def vector(text, name):
        m = re.search(r"std::vector<std::string>\s+" + name + r"\s*\{(.*?)\};", strip_comments(text), re.S)
        return re.findall(r'"([^"]+)"', m.group(1)) if m else []
    preset = src["Preset.cpp"]
    groups = [("print", vector(preset, "s_Preset_print_options")),
              ("filament", vector(preset, "s_Preset_filament_options")),
              ("printer", vector(preset, "s_Preset_printer_options") + vector(preset, "s_Preset_machine_limits_options"))]
    pc = strip_comments(src["PrintConfig.cpp"])
    opts = {}
    for block in re.split(r"\bdef\s*=\s*this->add(?:_nullable)?\(", pc)[1:]:  # also `auto x = def = this->add(`
        m = re.match(r'\s*"([^"]+)"\s*,\s*(co\w+)\s*\)', block)
        if not m or m.group(1) in opts:
            continue
        key, typ = m.groups()
        o = {"type": typ}
        if typ in ("coEnum", "coEnums"):
            enum = re.findall(r'def->enum_values\.(?:push_back|emplace_back)\(\s*"([^"]*)"\s*\)', block)
            if enum:
                o["enum"] = enum
        opts[key] = o
    for name, keys in groups:
        for k in keys:
            opts.setdefault(k, {}).setdefault("group", name)
    ext = func_body(pc, "void PrintConfigDef::init_extruder_option_keys()") or ""
    for k in re.findall(r'"([^"]+)"', ext):
        opts.setdefault(k, {}).setdefault("group", "printer")
    fil = re.search(r"m_filament_retract_keys\s*=\s*\{(.*?)\};", pc, re.S)
    for k in re.findall(r'"([^"]+)"', fil.group(1)) if fil else []:
        key = k if k.startswith("filament_") else "filament_" + k
        opts.setdefault(key, {}).setdefault("group", "filament")
    return dict(sorted(opts.items()))


def format_snapshot(src):
    """Constants, loader plate keys and normalized source of every Bambu code path the format rules rely on."""
    pp, hpp, b3mf, sl = src["PartPlate.cpp"], src["PartPlate.hpp"], src["bbs_3mf.cpp"], src["Slicing.cpp"]
    consts = {}
    m = re.search(r"LOGICAL_PART_PLATE_GAP\s*=\s*([0-9.\s/*+\-()]+);", pp)
    consts["plate_gap"] = eval(m.group(1), {"__builtins__": {}}) if m else None
    m = re.search(r"#define\s+MAX_PLATE_COUNT\s+(\d+)", hpp)
    consts["max_plates"] = int(m.group(1)) if m else None
    m = re.search(r"VERSION_BBS_3MF\s*=\s*(\d+)\s*;", b3mf)
    consts["bbs_3mf_version"] = int(m.group(1)) if m else None
    triangle_attrs = sorted(set(re.findall(r'const\s+char\s*\*\s*\w+\s*=\s*"(paint_\w+|face_property)"', b3mf)))
    start = b3mf.find("//plater")
    end = b3mf.find("_handle_end_config_metadata", start) if start >= 0 else -1
    block = strip_comments(b3mf[start:end]) if 0 <= start < end else ""
    plate_keys = []
    for name in re.findall(r"key\s*==\s*(\w+)", block):
        m = re.search(r"(?:const\s+char\s*\*|std::string)\s+" + name + r'\s*=\s*"([^"]*)"', b3mf)
        if m and m.group(1) not in plate_keys:
            plate_keys.append(m.group(1))
    fps = {
        "compute_colum_count": normalize(func_body(hpp, "inline int compute_colum_count(int count)")),
        "compute_origin": normalize(func_body(pp, "Vec3d PartPlateList::compute_origin(int i, int cols)")),
        "compute_shape_position": normalize(func_body(pp, "Vec2d PartPlateList::compute_shape_position(int index, int cols)")),
        "plate_stride_x": normalize(func_body(pp, "double PartPlateList::plate_stride_x()")),
        "plate_stride_y": normalize(func_body(pp, "double PartPlateList::plate_stride_y()")),
        "reset_size_signature": matching_lines(pp, r"void\s+PartPlateList::reset_size\("),
        "plate_size_from_bed": matching_lines(src["Plater.cpp"], r"partplate_list\.reset_size\(max\.x\(\)"),
        "printable_bounding_box": normalize(func_body(src["3DBed.cpp"], "BoundingBoxf3 Bed3D::calc_printable_bounding_box() const")),
        "axes_radii": matching_lines(src["3DBed.cpp"], r"Bed3D::Axes::Default(Tip|Stem)Radius\s*="),
        "volume_transform": matching_lines(b3mf, r"volume->(set_transformation\(comp_transformatino|source\.transform\s*=)"),
        "object_config_read": matching_lines(b3mf, r"config\.set_deserialize\(metadata\.key"),
        "object_config_write": matching_lines(b3mf, r"config\.opt_serialize\(key\)"),
        # model_settings elements the loader understands (KNOWN_MS_TAGS, GEOM_PART_TAGS) and their names
        "model_config_elements": matching_lines(b3mf, r"::strcmp\(\w+_TAG, name\) == 0"),
        "tag_and_key_names": matching_lines(b3mf, r"static constexpr const char\s*\*\s*\w+_(TAG|KEY)\s*="),
        "svg_attribute_names": matching_lines(b3mf, r"static constexpr const char\s*\*\s*SVG_\w+_ATTR\s*="),
        # emboss SVG sources are 3D/*.svg (SHAPE_SVG); text volumes keep their own frame
        "svg_in_archive": matching_lines(b3mf, r"boost::ends_with\(name, \"\.svg\"\)"),
        "text_volume_frame": matching_lines(b3mf, r"modify_to_center_geometry"),
        # brims are clipped to the printable area, so verify only checks the object itself against the bed
        "brim_printable_clip": matching_lines(src["Brim.cpp"], r"outside_printable_area"),
        # variable layer height: ports in the "variable layer height" section (slicing_params .. smooth_profile)
        "layer_slicing_parameters": normalize(func_body(sl, "SlicingParameters SlicingParameters::create_from_config(")),
        "layer_height_limits": normalize("\n".join(filter(None, [
            matching_lines(sl, r"(MIN_LAYER_HEIGHT|MIN_LAYER_HEIGHT_DEFAULT|LAYER_HEIGHT_CHANGE_STEP)\s*="),
            func_body(sl, "inline coordf_t min_layer_height_from_nozzle("),
            func_body(sl, "inline coordf_t max_layer_height_from_nozzle(")]))),
        "layer_from_slope": normalize(func_body(src["SlicingAdaptive.cpp"], "static inline float layer_height_from_slope(")),
        "adaptive_prepare": normalize(func_body(src["SlicingAdaptive.cpp"], "void SlicingAdaptive::prepare(")),
        "adaptive_next_layer": normalize(func_body(src["SlicingAdaptive.cpp"], "float SlicingAdaptive::next_layer_height(")),
        "adaptive_profile": normalize(func_body(sl, "std::vector<double> layer_height_profile_adaptive(")),
        "smooth_profile": normalize(func_body(sl, "std::vector<double> smooth_height_profile(")),
        "smooth_defaults": matching_lines(src["Slicing.hpp"], r"HeightProfileSmoothingParams\(\)\s*:"),
        "ranges_profile": normalize(func_body(sl, "std::vector<coordf_t> layer_height_profile_from_ranges(")),
        "object_layers": normalize(func_body(sl, "std::vector<coordf_t> generate_object_layers(")),
        "profile_validation": normalize(func_body(src["PrintObject.cpp"],
                                                  "bool PrintObject::update_layer_height_profile(")),
        "profile_file_read": normalize(func_body(b3mf, "void _BBS_3MF_Importer::_extract_layer_heights_profile_config_from_archive(")),
        "profile_file_write": normalize(func_body(b3mf, "bool _BBS_3MF_Exporter::_add_layer_height_profile_file_to_archive(")),
        # filament_dev_value_count format and how Bambu uses it (filament_dev_counts, keep_filaments)
        "filament_dev_value_count": normalize("\n".join(filter(None, [
            func_body(src["PresetBundle.cpp"], "void store_filament_dev_value_counts("),
            func_body(src["PresetBundle.cpp"], "std::vector<size_t> parse_filament_dev_value_counts("),
            func_body(src["PresetBundle.cpp"], "FilamentDevValueSplitter(DynamicPrintConfig &config")]))),
    }
    return {"constants": consts, "plate_keys": plate_keys, "triangle_attributes": triangle_attrs, "fingerprints": fps}


def diff_options(old, new):
    lines = []
    for k in sorted(set(old) | set(new)):
        a, b = old.get(k), new.get(k)
        if a == b:
            continue
        if a is None:
            lines.append("+ %s %s" % (k, b))
        elif b is None:
            lines.append("- %s (removed from Bambu Studio)" % k)
        else:
            changes = []
            for f in ("type", "group"):
                if a.get(f) != b.get(f):
                    changes.append("%s %s -> %s" % (f, a.get(f), b.get(f)))
            ea, eb = a.get("enum", []), b.get("enum", [])
            if ea != eb:
                changes.append("enum +%s -%s" % ([v for v in eb if v not in ea], [v for v in ea if v not in eb]))
            lines.append("~ %s: %s" % (k, "; ".join(changes)))
    return lines


def update_catalog(source=None, ref="master", write=False, accept_format=False):
    import datetime
    src, sha = fetch_sources(source, ref)
    origin = {"repo": BAMBU_REPO, "ref": ref, "sha": sha, "local_source": source,
              "fetched": datetime.date.today().isoformat()}
    print("Bambu Studio source: %s @ %s%s" % (source or BAMBU_REPO, ref, " (%s)" % sha[:12] if sha else ""))
    try:
        releases = bambu_releases()
    except (OSError, ValueError) as e:
        releases = []
        print("Bambu Studio releases: could not read them from GitHub (%s)" % e)
    if releases:
        top = newest_tested()
        newer = [r for r in releases if top and r[0] > top]
        print("Bambu Studio releases: newest %s (%s%s); newest tested %s" % (
            version_str(releases[0][0]), releases[0][1], ", beta" if releases[0][2] else "", version_str(top)))
        if newer:
            print("  %d release(s) newer than tested: pull MakerWorld projects saved by them with "
                  "`bambu3mf.py fetch-corpus DIR`, then `selftest` them" % len(newer))

    new_opts = generate_options(src)
    old_opts = load_json(OPTIONS_PATH)["options"] if os.path.exists(OPTIONS_PATH) else {}
    changes = diff_options(old_opts, new_opts)
    print("setting catalog: %d settings, %d changed vs current" % (len(new_opts), len(changes)))
    for line in changes[:60]:
        print("  " + line)
    if len(changes) > 60:
        print("  ... %d more" % (len(changes) - 60))

    old_fmt = load_json(FORMAT_PATH) if os.path.exists(FORMAT_PATH) else {}
    snap = format_snapshot(src)
    fmt_changes = []
    for k, v in snap["constants"].items():
        if old_fmt.get("constants", {}).get(k) != v:
            fmt_changes.append("constant %s: %r -> %r" % (k, old_fmt.get("constants", {}).get(k), v))
    if old_fmt.get("triangle_attributes") != snap["triangle_attributes"]:
        before = set(old_fmt.get("triangle_attributes", []))
        fmt_changes.append("per-triangle attributes (painting etc.; update TRIANGLE_DATA_NAMES): +%s -%s"
                           % (sorted(set(snap["triangle_attributes"]) - before),
                              sorted(before - set(snap["triangle_attributes"]))))
    if old_fmt.get("plate_keys") != snap["plate_keys"]:
        before = set(old_fmt.get("plate_keys", []))
        fmt_changes.append("loader plate keys: +%s -%s" % (sorted(set(snap["plate_keys"]) - before),
                                                           sorted(before - set(snap["plate_keys"]))))
    for k, v in snap["fingerprints"].items():
        old = old_fmt.get("fingerprints", {}).get(k)
        if old != v:
            fmt_changes.append("code %s changed%s:\n      was: %s\n      now: %s" % (
                k, " (NOT FOUND in source)" if v is None else "", (old or "-")[:400], (v or "-")[:400]))
    missing_keys = sorted(v for v in PLATE_KEYS.values() if v not in snap["plate_keys"])
    if missing_keys:
        fmt_changes.append("plate keys the spec can set are no longer read by the loader: %s" % missing_keys)
    print("format rules: %s" % ("unchanged" if not fmt_changes else "%d change(s) need review" % len(fmt_changes)))
    for c in fmt_changes:
        print("  " + c)

    new_cols = generate_filament_colours(src["filaments_color_codes.json"])
    old_cols = load_json(COLOURS_PATH)["colours"] if os.path.exists(COLOURS_PATH) else []
    ident = lambda c: (c["line"], c["name"], tuple(c["colours"]))
    added = sorted({ident(c) for c in new_cols} - {ident(c) for c in old_cols})
    removed = sorted({ident(c) for c in old_cols} - {ident(c) for c in new_cols})
    print("filament colours: %d spools, +%d -%d vs current" % (len(new_cols), len(added), len(removed)))
    for tag, items in (("+", added), ("-", removed)):
        for line, name, cols in items[:30]:
            print("  %s %s %s %s" % (tag, line, name, " ".join(cols)))

    if write:
        save_json(COLOURS_PATH, {"_source": dict(origin, note="resources/profiles/BBL/filament/filaments_color_codes.json"),
                                 "colours": new_cols})
        print("wrote %s" % COLOURS_PATH)
        save_json(OPTIONS_PATH, {"_source": dict(origin, note="types/enums from PrintConfig.cpp (coEnum/coEnums), "
                                                 "groups from Preset.cpp; extruder keys = printer; filament_<retract key> "
                                                 "overrides = filament"), "options": new_opts})
        print("wrote %s" % OPTIONS_PATH)
        if not fmt_changes or accept_format:
            data = dict(old_fmt)
            data.update(snap)
            data["source"] = origin
            data.setdefault("tested_versions", [])
            save_json(FORMAT_PATH, data)
            print("wrote %s" % FORMAT_PATH)
    if fmt_changes and not accept_format:
        print("\nBambu changed code the format rules depend on. Review each change above against bambu3mf.py "
              "(plate_columns/plate_origin, PLATE_KEYS, component-transform placement, metadata serialization, the "
              "layer-height ports slicing_params..smooth_profile), "
              "fix the script if the behaviour changed, run `selftest` on projects saved by the new Bambu Studio, "
              "then rerun with --write --accept-format.")
        return 3
    return 0


# ---------------------------------------------------------------- fetch-corpus
MW_API = "https://makerworld.com/api/v1/"
# Search terms that between them reach most of what the format model handles (multi-plate, painting, text/SVG
# emboss, pauses, colour changes, modifiers, print-in-place, dual nozzle, many printers).
CORPUS_KEYWORDS = ("multicolor", "articulated dragon", "print in place", "gridfinity", "lithophane", "vase mode",
                   "fidget", "cosplay helmet", "planter", "desk organizer", "H2D dual nozzle", "multi plate",
                   "magnet insert pause", "color change by layer", "fuzzy skin", "support painting", "modifier",
                   "sign", "keychain", "board game insert", "puzzle", "lamp", "rc car", "H2S", "A1 mini",
                   "miniature", "text emboss", "hinge box")


def github_api(url):
    """GET a GitHub API URL -> JSON; sends $GITHUB_TOKEN when set (the anonymous limit is 60 calls/hour per IP,
    shared by every job on a CI runner's address)."""
    from urllib.request import Request, urlopen
    headers = {"User-Agent": "bambu3mf", "Accept": "application/vnd.github+json"}
    if os.environ.get("GITHUB_TOKEN"):
        headers["Authorization"] = "Bearer " + os.environ["GITHUB_TOKEN"]
    return json.loads(urlopen(Request(url, headers=headers), timeout=30).read())


def bambu_releases():
    """[(version, publish date 'YYYY-MM-DD', prerelease)] of Bambu Studio's GitHub releases, newest first."""
    data = github_api("https://api.github.com/repos/%s/releases?per_page=100" % BAMBU_REPO)
    out = [(parse_version(r.get("tag_name")), (r.get("published_at") or "")[:10], bool(r.get("prerelease")))
           for r in data]
    return sorted((r for r in out if r[0]), reverse=True)


def mw_get(path, token=None):
    """MakerWorld API call -> JSON. Error responses (403 'log in', ...) raise Fail with MakerWorld's message."""
    from urllib.error import HTTPError
    from urllib.request import Request, urlopen
    headers = {"User-Agent": "bambu3mf"}
    if token:
        headers["Authorization"] = "Bearer " + token
    try:
        return json.loads(urlopen(Request(MW_API + path, headers=headers), timeout=30).read())
    except HTTPError as e:
        body = e.read().decode("utf-8", "replace")
        try:
            body = json.loads(body).get("error") or body
        except ValueError:
            pass
        raise Fail("MakerWorld %s: HTTP %d %s" % (path.split("?")[0], e.code, body[:200]))


def firefox_profiles():
    import glob
    roots = [os.path.expanduser("~/.mozilla/firefox"), os.path.expanduser("~/snap/firefox/common/.mozilla/firefox"),
             os.path.expanduser("~/Library/Application Support/Firefox/Profiles")]
    if os.environ.get("APPDATA"):
        roots.append(os.path.join(os.environ["APPDATA"], "Mozilla", "Firefox", "Profiles"))
    roots += glob.glob("/mnt/c/Users/*/AppData/Roaming/Mozilla/Firefox/Profiles")  # WSL
    return [p for r in roots for p in glob.glob(os.path.join(r, "*")) if os.path.exists(os.path.join(p, "cookies.sqlite"))]


def firefox_token(profile=None):
    """MakerWorld login token (the `token` cookie) from Firefox, newest unexpired one over all profiles."""
    import shutil
    import sqlite3
    import tempfile
    import time
    best = None
    for p in [profile] if profile else firefox_profiles():
        tmp = tempfile.mkdtemp(prefix="bambu3mf-ff-")  # Firefox locks the live database; read a copy
        try:
            for suffix in ("", "-wal", "-shm"):
                if os.path.exists(os.path.join(p, "cookies.sqlite" + suffix)):
                    shutil.copy(os.path.join(p, "cookies.sqlite" + suffix), tmp)
            con = sqlite3.connect(os.path.join(tmp, "cookies.sqlite"))
            try:
                rows = con.execute("SELECT value, expiry FROM moz_cookies WHERE name = 'token' "
                                   "AND host LIKE '%makerworld.com'").fetchall()
            finally:
                con.close()
        except (OSError, sqlite3.Error):
            rows = []
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
        for value, expiry in rows:
            expiry = expiry / 1000 if expiry > 1e11 else expiry  # newer Firefox stores milliseconds
            if expiry > time.time() and (best is None or expiry > best[1]):
                best = (value, expiry)
    return best[0] if best else None


def corpus_candidates(keywords, since, per_keyword):
    """Instances of MakerWorld designs found by `keywords` (newest uploads first when `since` is given; then only
    instances created on/after it), with the metadata the selection needs."""
    import concurrent.futures as cf
    import urllib.parse
    designs = {}
    for kw in keywords:
        q = "search-service/select/design2?keyword=%s&offset=0&limit=%d%s" % (
            urllib.parse.quote(kw), min(per_keyword, 50), "&orderBy=newUploads" if since else "")
        for h in mw_get(q).get("hits") or []:
            if not since or (h.get("createTime") or "")[:10] >= since:
                designs.setdefault(h["id"], {"title": h.get("title") or "", "kw": kw})

    def detail(did):
        try:
            d = mw_get("design-service/design/%d" % did)
        except (Fail, OSError, ValueError):
            return []
        out = []
        for inst in d.get("instances") or []:
            ext = inst.get("extention")
            if isinstance(ext, str):
                try:
                    ext = json.loads(ext)
                except ValueError:
                    ext = {}
            mi = (ext or {}).get("modelInfo") or {}
            comp = mi.get("compatibility") or {}
            out.append({"design": did, "inst": inst["id"], "ititle": inst.get("title"),
                        "printer": comp.get("devProductName"), "nozzle": comp.get("nozzleDiameter"),
                        "plates": len(mi.get("plates") or []), "mats": inst.get("materialCnt") or 0,
                        "size": (mi.get("f3mf") or {}).get("size") or 0, "downloads": inst.get("downloadCount") or 0,
                        "created": (inst.get("createTime") or "")[:10], "mixed": bool(mi.get("hasFilamentMixed")),
                        "title": designs[did]["title"], "kw": designs[did]["kw"],
                        "url": "https://makerworld.com/en/models/%d" % did})
        return out

    with cf.ThreadPoolExecutor(6) as ex:
        insts = [i for out in ex.map(detail, list(designs)) for i in out]
    return [i for i in insts if not since or i["created"] >= since]


def corpus_features(i):
    p, m = i["plates"], i["mats"]
    return {"printer:%s" % i["printer"], "nozzle:%s" % i["nozzle"], "kw:" + i["kw"], "mixed:%s" % i["mixed"],
            "plates:" + ("1" if p <= 1 else "2-3" if p <= 3 else "4-9" if p <= 9 else "10+"),
            "mats:" + ("1" if m <= 1 else "2-3" if m <= 3 else "4-6" if m <= 6 else "7+")}


def write_manifest(path, entries):
    tmp = path + ".tmp-write"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(entries, f, indent=1, ensure_ascii=False)
        f.write("\n")
    os.replace(tmp, path)


def fetch_corpus(out_dir, count=10, min_version=None, any_version=False, since=None, keywords=CORPUS_KEYWORDS,
                 per_keyword=10, max_mb=80, firefox=None, dry_run=False):
    """Download MakerWorld projects for `selftest` into out_dir and list them in its manifest.json. By default only
    files saved by a Bambu Studio newer than the newest tested version are kept. Returns an exit code."""
    import time
    from urllib.request import Request, urlopen
    top = newest_tested()
    minv = parse_version(min_version) if min_version else None
    if min_version and not minv:
        raise Fail("--min-version %r is not a version like 02.10.00.50" % min_version)
    if not any_version and not since:
        try:
            releases = bambu_releases()
        except (OSError, ValueError) as e:
            raise Fail("cannot read Bambu Studio releases from GitHub (%s); pass --since DATE" % e)
        if not minv:
            newer = [r for r in releases if top and r[0] > top]
            if not newer:
                print("no Bambu Studio release is newer than the newest tested %s (newest release %s); nothing to "
                      "fetch. --any-version or --min-version fetch anyway."
                      % (version_str(top), version_str(releases[0][0]) if releases else "unknown"))
                return 0
            minv = newer[-1][0]
        published = [r[1] for r in releases if r[0] >= minv]
        since = min(published) if published else None  # nothing can be saved by minv before its first release
    print("fetching up to %d project(s) saved by Bambu Studio %s, uploaded since %s"
          % (count, ">= " + version_str(minv) if minv else "any version", since or "any date"))

    os.makedirs(out_dir, exist_ok=True)
    man_path = os.path.join(out_dir, "manifest.json")
    manifest = load_json(man_path) if os.path.exists(man_path) else []
    have = {e.get("design") for e in manifest}
    pool = [i for i in corpus_candidates(keywords, since, per_keyword)
            if i["design"] not in have and 0 < i["size"] <= max_mb * 1e6]
    print("%d candidate instance(s) from %d search term(s)" % (len(pool), len(keywords)))

    token = None
    if not dry_run:
        token = os.environ.get("MAKERWORLD_TOKEN") or (firefox_token(firefox or None) if firefox is not None else None)
        if not token:
            raise Fail("MakerWorld only serves project files to logged-in users: log in to makerworld.com in a "
                       "browser and set MAKERWORLD_TOKEN to its `token` cookie, or pass --firefox to read it from "
                       "Firefox (%s)" % ("no unexpired token found" if firefox is not None else "not asked"))
    n = max([int(m.group(1)) for e in manifest for m in [re.match(r"(\d+)_", e.get("file", ""))] if m], default=0)
    covered, kept = set(), []
    while len(kept) < count and pool:
        best = max(pool, key=lambda i: (len(corpus_features(i) - covered), (i["plates"] + i["mats"]) * 0.01,
                                        i["downloads"]))
        pool.remove(best)
        label = "%s %r [%s, %d plate(s), %d filament(s), %.1f MB]" % (
            best["url"], best["title"][:60], best["printer"], best["plates"], best["mats"], best["size"] / 1e6)
        if dry_run:
            print("  would fetch " + label)
            kept.append(best)
            covered |= corpus_features(best)
            pool = [i for i in pool if i["design"] != best["design"]]
            continue
        part = os.path.join(out_dir, ".fetch-%d.part" % best["inst"])
        try:
            link = mw_get("design-service/instance/%d/f3mf?type=download" % best["inst"], token)
            if "url" not in link:
                raise Fail(link.get("error") or "no download link")
            with urlopen(Request(link["url"], headers={"User-Agent": "bambu3mf"}), timeout=300) as r, \
                    open(part, "wb") as f:
                while True:
                    chunk = r.read(1 << 20)
                    if not chunk:
                        break
                    f.write(chunk)
            if not zipfile.is_zipfile(part):
                raise Fail("not a 3MF (zip) file")
            proj = Project(part)
            ver = project_version(proj)
            proj.zip.close()
        except (Fail, OSError, ET.ParseError, KeyError) as e:
            if os.path.exists(part):
                os.remove(part)
            if "log in" in str(e).lower():
                raise Fail("MakerWorld refused the login token (expired?): %s" % e)
            print("  skip %s: %s" % (label, e))
            continue
        finally:
            time.sleep(1)  # be polite to MakerWorld
        if minv and (ver is None or ver < minv):
            os.remove(part)
            print("  skip %s: saved by Bambu Studio %s" % (label, version_str(ver)))
            continue
        n += 1
        name = "%02d_%s_%s.3mf" % (n, re.sub(r"\W+", "", best["printer"] or "x"),
                                   re.sub(r"[^A-Za-z0-9._-]+", "_", best["title"])[:50].strip("_") or "model")
        dest = os.path.join(out_dir, name)
        os.replace(part, dest)
        entry = dict(best, file=name, bambu_version=version_str(ver), fetched=time.strftime("%Y-%m-%d"))
        proj = Project(dest)
        try:
            entry["holds"] = template_summary(proj)
        except (Fail, ET.ParseError, KeyError, ValueError) as e:
            entry["holds"] = ["unreadable by bambu3mf: %s" % e]
        finally:
            proj.zip.close()
        manifest.append(entry)
        write_manifest(man_path, manifest)
        kept.append(dest)
        covered |= corpus_features(best)
        pool = [i for i in pool if i["design"] != best["design"]]
        print("  fetched %s -> %s (Bambu Studio %s)%s" % (label, name, version_str(ver),
                                                         "; " + "; ".join(entry["holds"]) if entry["holds"] else ""))
    if dry_run:
        return 0
    print("%d project(s) fetched into %s (listed in manifest.json)" % (len(kept), out_dir))
    if len(kept) < count:
        print("fewer than %d: not enough uploads saved by that version yet (try again later, --per-keyword, "
              "or --keyword)" % count)
    if kept:
        print("next: python3 %s selftest %s" % (os.path.abspath(__file__), " ".join(kept)))
    return 0


# ---------------------------------------------------------------- CLI
def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sp = ap.add_subparsers(dest="cmd", required=True)
    a = sp.add_parser("inspect", help="summarize a Bambu project 3MF")
    a.add_argument("file")
    a.add_argument("--json", action="store_true")
    a = sp.add_parser("extract", help="write each object's mesh as STL")
    a.add_argument("file")
    a.add_argument("out_dir")
    a.add_argument("--frame", choices=["plate", "source"], default="plate",
                   help="plate: as placed on its own plate's bed (default); source: original STL coordinates when recorded")
    a.add_argument("--plate", type=int, help="only objects on this plate (1-based)")
    a.add_argument("--include-modifiers", action="store_true")
    a.add_argument("--spec", action="store_true",
                   help="write every part plus spec.json that rebuilds the project keeping its settings, painting, "
                        "brim ears and layer data (edit the spec, then `build` it)")
    a = sp.add_parser("build", help="build a project 3MF from a spec (see SKILL.md)")
    a.add_argument("spec")
    a = sp.add_parser("verify", help="structural + geometry checks")
    a.add_argument("file")
    a = sp.add_parser("selftest", help="round-trip check of the skill against projects saved by Bambu Studio")
    a.add_argument("files", nargs="+")
    a.add_argument("--keep", metavar="DIR", help="keep each round trip's STLs, spec and rebuilt 3MF under DIR")
    a.add_argument("--record", action="store_true", help="add the Bambu versions of passing files to the tested list")
    a = sp.add_parser("match-colours", help="nearest official Bambu filament colours to the given colours")
    a.add_argument("colours", nargs="*", metavar="#RRGGBB")
    a.add_argument("--lines", default="PLA Basic,PLA Matte",
                   help="comma-separated filament lines (default 'PLA Basic,PLA Matte'; `--lines list` shows all)")
    a.add_argument("--template", help="only lines this Bambu project has a filament preset for (what build can use)")
    a.add_argument("--top", type=int, default=3, help="candidates per colour (default 3)")
    a = sp.add_parser("update-catalog", help="refresh the setting catalog and check format rules against Bambu's source")
    a.add_argument("--source", metavar="DIR", help="local BambuStudio checkout instead of GitHub")
    a.add_argument("--ref", default="master", help="git ref on GitHub (default master)")
    a.add_argument("--write", action="store_true", help="write the refreshed catalog (default: report only)")
    a.add_argument("--accept-format", action="store_true",
                   help="also accept changed format fingerprints (only after review and a passing selftest)")
    a = sp.add_parser("fetch-corpus", help="download MakerWorld projects saved by a new Bambu Studio for selftest")
    a.add_argument("out_dir", help="corpus folder; new files are numbered after the ones in its manifest.json")
    a.add_argument("--count", type=int, default=10, help="projects to keep (default 10)")
    v = a.add_mutually_exclusive_group()
    v.add_argument("--min-version", help="keep files saved by this Bambu Studio version or newer "
                                         "(default: the oldest release newer than the newest tested version)")
    v.add_argument("--any-version", action="store_true", help="keep files saved by any version")
    a.add_argument("--since", metavar="YYYY-MM-DD",
                   help="only uploads from this date (default: the release date of the minimum version)")
    a.add_argument("--keyword", action="append", help="search term (repeatable; default: a built-in feature list)")
    a.add_argument("--per-keyword", type=int, default=10, help="designs looked at per search term (default 10, max 50)")
    a.add_argument("--max-mb", type=float, default=80, help="skip project files larger than this (default 80)")
    a.add_argument("--firefox", nargs="?", const="", metavar="PROFILE",
                   help="read the MakerWorld login token from Firefox (default profile search; else $MAKERWORLD_TOKEN)")
    a.add_argument("--dry-run", action="store_true", help="list what would be fetched; no login needed")
    args = ap.parse_args(argv)
    try:
        if args.cmd == "inspect":
            data = inspect(args.file)
            if args.json:
                print(json.dumps(data, indent=2))
            else:
                for k, v in data["project_settings"].items():
                    print("%-30s %s" % (k, v))
                for pl in data["plates"]:
                    print("\nplate %d %r: %d object(s) %s" % (pl["plate"], pl["name"], len(pl["object_ids"]),
                                                           " ".join("%s=%s" % kv for kv in pl["settings"].items())))
                if data["holds"]:
                    print("\nproject data beyond geometry: %s" % "; ".join(data["holds"]))
                paint, hint = split_triangle_data(data["per_triangle_data"])
                if paint:
                    print("\nWARNING painting in this project: %s. Plain `extract` STLs lose it; `extract --spec` + "
                          "`build` re-attaches it while the painted parts' geometry is unchanged."
                          % triangle_data_text(paint))
                if hint:
                    print("\nnote: %s (not user painting)." % triangle_data_text(hint))
                for t in data["never_carried"]:
                    print("\nWARNING never carried by build: %s" % t)
                for o in data["objects"]:
                    print("\nobject %s (number %d) %r on plate %d at %s" % (o["id"], o["number"], o["name"], o["plate"],
                                                                            o["position"]))
                    if o["bound"]:
                        print("    bound data: %s" % ", ".join("%s=%s" % kv for kv in o["bound"].items()))
                    for k, v in o["settings"].items():
                        print("    %-34s %s" % (k, v))
                    for p in o["parts"]:
                        print("  part %s %s %r %d tris bounds %s%s" % (p["id"], p["subtype"], p["name"], p["triangles"], p["bounds"],
                                                                       "  [%s]" % triangle_data_text(p["per_triangle_data"])
                                                                       if p["per_triangle_data"] else ""))
                        pf = p["paint_filaments"]
                        if pf:
                            colours = data["project_settings"].get("filament_colour") or []
                            base = p["filament"] or o["filament"]
                            print("      painted with: %s; unpainted %s (filament %d%s)" % (
                                "; ".join("filament %s%s %s tris" % (
                                    f, " " + colours[int(f) - 1] if int(f) <= len(colours) else "", "{:,}".format(n))
                                    for f, n in pf["filaments"].items()),
                                "{:,}".format(pf["unpainted"]), base,
                                " " + colours[base - 1] if base <= len(colours) else ""))
                        for k, v in p["settings"].items():
                            print("      %-32s %s" % (k, v))
        elif args.cmd == "extract":
            if args.spec:
                spec_path, warns = make_spec(args.file, args.out_dir)
                spec = load_json(spec_path)
                print("wrote %s: %d object(s) on %d plate(s), STLs beside it" % (spec_path, len(spec["objects"]),
                                                                                 len(spec["plates"])))
                held = template_summary(open_project(args.file))
                if held:
                    print("build keeps (while the STLs are unchanged): %s" % "; ".join(held))
                for w in warns:
                    print("WARNING " + w)
            else:
                extract(args.file, args.out_dir, args.frame, args.include_modifiers, args.plate)
        elif args.cmd == "build":
            out, report = build(args.spec)
            for line in report["info"]:
                print("  " + line)
            for c in report.get("carried", []):
                print("  carried: " + c)
            for c in report.get("layer_heights", []):
                print("  layer heights: " + c)
            for c in report.get("layer_controls", []):
                print("  " + c)
            for c in report.get("filaments", []):
                print("  " + c if c.startswith("WARNING") else "  filament match: " + c)
            overlaps = [w for w in report["warnings"] if " overlaps " in w]
            for w in report["warnings"]:
                if w not in overlaps or len(overlaps) <= 3 or w in overlaps[:3]:
                    print("  WARNING " + w)
            if len(overlaps) > 3:
                print("  WARNING ... %d more bounding-box overlaps (`verify` lists them all)" % (len(overlaps) - 3))
            print("wrote %s (verified)" % out)
        elif args.cmd == "verify":
            report = verify(args.file)
            print("  saved by Bambu Studio %s" % version_str(report.get("version")))
            for line in report["info"]:
                print("  " + line)
            for w in report["warnings"]:
                print("  WARNING " + w)
            for e in report["errors"]:
                print("  ERROR " + e)
            print("OK" if not report["errors"] else "FAILED (%d errors)" % len(report["errors"]))
            return 1 if report["errors"] else 0
        elif args.cmd == "selftest":
            return selftest(args.files, args.keep, args.record)
        elif args.cmd == "match-colours":
            if args.lines == "list":
                cat = filament_colours_catalog()
                for line in sorted({c["line"] for c in cat}):
                    print("%-28s %d colours" % (line, sum(1 for c in cat if c["line"] == line and len(c["colours"]) == 1)))
                return 0
            if not args.colours:
                raise Fail("give one or more colours, e.g. match-colours '#8FB967'")
            lines = [l.strip() for l in args.lines.split(",") if l.strip()]
            candidates = colour_candidates(lines)
            if args.template:
                ids = set(open_project(args.template).settings.get("filament_ids", []))
                skipped = sorted({c["line"] for c in candidates if c["fila_id"] not in ids})
                candidates = [c for c in candidates if c["fila_id"] in ids]
                if skipped:
                    print("not in the template (no preset to copy): %s" % ", ".join(skipped))
            for colour in args.colours:
                if not re.fullmatch(r"#?[0-9A-Fa-f]{6}", colour):
                    raise Fail("colour %r is not #RRGGBB" % colour)
                colour = "#" + colour.lstrip("#").upper()
                print(colour)
                for de, c in nearest_colours(colour, candidates, args.top):
                    print("  dE00 %5.1f  Bambu %-12s %-20s %s  (code %s)" % (de, c["line"], c["name"], c["colours"][0], c["code"]))
        elif args.cmd == "update-catalog":
            return update_catalog(args.source, args.ref, args.write, args.accept_format)
        elif args.cmd == "fetch-corpus":
            return fetch_corpus(args.out_dir, args.count, args.min_version, args.any_version, args.since,
                                tuple(args.keyword or CORPUS_KEYWORDS), args.per_keyword, args.max_mb, args.firefox,
                                args.dry_run)
    except Fail as e:
        print("error: %s" % e, file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
