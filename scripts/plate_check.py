#!/usr/bin/env python3
"""Check one plate of a Bambu Studio project for likely print problems, before printing.

    python3 plate_check.py PROJECT.3mf --plate N [--slice] [--out DIR] [--json]

Reads the plate's parts (as placed on the bed) and the project's settings, and reports, per part:
size, filament slot and colour, brim setting, bed contact area, height on that base, the thinnest
cross-section, where the part stands alone on the plate, areas printed over nothing (overhangs and
bridges) and islands that start in mid-air; and the gaps between parts on the first layer.

--slice also slices the plate with Bambu Studio's command line and reports what the slicer did on the
first layer: which parts got a brim, how wide, and whose brims or parts touch. It writes plate_N_layer1.png
(first-layer toolpaths: red brim, blue walls, yellow fill) to --out. Without --slice, whether `auto_brim`
adds a brim is not known: the slicer decides per part.

Needs numpy, trimesh and shapely (bambu3mf.py itself needs none). The flags are hints, not verdicts:
each comes with the numbers it rests on.
"""
import argparse
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile

import numpy as np
import shapely
import trimesh
from shapely.geometry import LineString, MultiPolygon, Point, Polygon
from shapely.ops import unary_union

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bambu3mf as B  # noqa: E402

FIRST_Z = 0.1            # mm: the first-layer footprint is the section here
OVERHANG_TOL = 0.2       # mm: a layer may stick out this far past the one below without support (half a 0.4 nozzle)
MAX_SECTIONS = 400
GAP_WARN = 3.0           # mm: first-layer gaps below this merge brims and invite the nozzle to drag between parts
RUNS_INTO = 0.5          # mm: a brim this close to another part's footprint runs into it (they fuse on the first layer)
TALL_RATIO = 3.0         # height / sqrt(contact area) above this: a tall part on a small base
SMALL_CONTACT = 60.0     # mm2
BAMBU_WSL = "/mnt/c/Program Files/Bambu Studio/bambu-studio.exe"


def fail(msg):
    print("plate_check: " + msg, file=sys.stderr)
    sys.exit(2)


# ---------------------------------------------------------------- reading the plate
def plate_parts(path, plate):
    """[(object, part name, trimesh.Trimesh in plate coordinates)] for the plate's normal parts, and the project."""
    proj = B.open_project(path)
    plate_of, count = proj.plate_of(), max(len(proj.plates()), 1)
    if plate < 1 or plate > count:
        fail("plate %d: the project has %d plate(s)" % (plate, count))
    ox, oy = B.plate_origin(plate, count, proj.settings) if B.bed_bounds(proj.settings) else (0.0, 0.0)
    out = []
    for o in proj.objects():
        if plate_of.get(o["id"], 1) != plate:
            continue
        for p in o["parts"]:
            if p["subtype"] != "normal_part":
                continue
            m = p["mesh"].moved(-ox, -oy, 0.0)
            tm = trimesh.Trimesh(np.asarray(m.v, float).reshape(-1, 3), np.asarray(m.f, int).reshape(-1, 3), process=False)
            out.append((o, p["name"] or o["name"], tm))
    if not out:
        fail("no objects on plate %d" % plate)
    return proj, out


def as_list(v):
    return v if isinstance(v, list) else [v]


def setting(obj, proj, key, default=None):
    if key in obj["settings"]:
        return obj["settings"][key]
    v = proj.settings.get(key, default)
    return v[0] if isinstance(v, list) and v else v


def num(v, default=0.0):
    try:
        return float(str(v).split(",")[0].rstrip("%"))
    except (TypeError, ValueError):
        return default


def section(mesh, z):
    s = mesh.section(plane_origin=[0, 0, z], plane_normal=[0, 0, 1])
    if s is None:
        return Polygon()
    p, _ = s.to_2D(to_2D=np.eye(4))
    return unary_union([g.buffer(0) for g in p.polygons_full]) if len(p.polygons_full) else Polygon()


def pieces(g):
    if g.is_empty:
        return []
    return list(g.geoms) if isinstance(g, MultiPolygon) or hasattr(g, "geoms") else [g]


def width_of(g):
    """A polygon's narrow width: the diameter of the largest circle inside it (a strip's width, a disc's diameter)."""
    if g.is_empty or g.area <= 0:
        return 0.0
    return 2 * shapely.maximum_inscribed_circle(g, tolerance=0.05).length


# ---------------------------------------------------------------- geometry per part
def analyse_part(mesh, layer_h):
    H = float(mesh.bounds[1][2] - mesh.bounds[0][2])
    step = max(layer_h, H / MAX_SECTIONS)
    zs = [FIRST_Z] + list(np.arange(FIRST_Z + step, H - 1e-3, step))
    secs = [section(mesh, z) for z in zs]
    base = secs[0]
    above = [(z, s) for z, s in zip(zs, secs) if 1.0 <= z <= H - 1.0 and not s.is_empty]   # not a chamfered top
    thin = min(above, key=lambda t: t[1].area) if above else (FIRST_Z, base)
    overhangs, floating = [], []
    for (z0, prev), (z, cur) in zip(zip(zs, secs), list(zip(zs, secs))[1:]):
        if cur.is_empty:
            continue
        support = prev.buffer(OVERHANG_TOL * step / layer_h if layer_h else OVERHANG_TOL)
        for isl in pieces(cur):
            if prev.is_empty or isl.intersection(prev).area < 1e-6:
                floating.append({"z": round(z, 2), "area": round(isl.area, 1)})
                continue
            free = isl.difference(support)
            for f in pieces(free):
                if f.area >= 1.0:
                    overhangs.append({"z": round(z, 2), "area": round(f.area, 1), "width": round(width_of(f), 1)})
    overhangs.sort(key=lambda d: -d["area"])
    n_base = len(pieces(base))
    return {
        "height": round(H, 2), "contact_mm2": round(base.area, 1), "contact_pieces": n_base,
        "contact_width": round(min((width_of(g) for g in pieces(base)), default=0.0), 1),
        "slenderness": round(H / math.sqrt(base.area), 1) if base.area > 0 else None,
        "thinnest_mm2": round(thin[1].area, 1), "thinnest_z": round(thin[0], 1),
        "overhangs": overhangs[:5], "overhang_total_mm2": round(sum(d["area"] for d in overhangs), 1),
        "floating": floating[:5],
    }, base


# ---------------------------------------------------------------- slicing
def win_path(p):
    return subprocess.run(["wslpath", "-w", p], capture_output=True, text=True, check=True).stdout.strip()


def find_bambu(arg):
    for c in (arg, os.environ.get("BAMBU_STUDIO"), BAMBU_WSL, shutil.which("bambu-studio"),
              "/Applications/BambuStudio.app/Contents/MacOS/BambuStudio"):
        if c and os.path.isfile(c):
            return c
    return None


def slice_plate(path, plate, exe):
    """Bambu Studio CLI slice of one plate -> (gcode text, result.json dict).  A Windows exe run from WSL gets a
    copy of the project in the Windows temp folder (it cannot always read WSL paths)."""
    wsl_win = exe.lower().endswith(".exe") and shutil.which("wslpath")
    if wsl_win:
        tmp = subprocess.run(["cmd.exe", "/c", "echo %TEMP%"], capture_output=True, text=True,
                             cwd="/mnt/c").stdout.strip()
        root = subprocess.run(["wslpath", "-u", tmp], capture_output=True, text=True, check=True).stdout.strip()
        work = tempfile.mkdtemp(prefix="plate_check_", dir=root)
    else:
        work = tempfile.mkdtemp(prefix="plate_check_")
    try:
        src = os.path.join(work, "in.3mf")
        shutil.copyfile(path, src)
        outd = os.path.join(work, "out")
        os.makedirs(outd)
        args = [exe, "--slice", str(plate), "--outputdir", win_path(outd) if wsl_win else outd,
                win_path(src) if wsl_win else src]
        r = subprocess.run(args, capture_output=True, text=True, timeout=900,
                           cwd=os.path.dirname(exe) if wsl_win else None)
        res_p, g_p = os.path.join(outd, "result.json"), os.path.join(outd, "plate_%d.gcode" % plate)
        res = json.load(open(res_p, encoding="utf-8")) if os.path.isfile(res_p) else {}
        if not os.path.isfile(g_p):
            fail("Bambu Studio did not slice plate %d (exit %d): %s" % (
                plate, r.returncode, res.get("error_string") or (r.stdout + r.stderr)[-600:]))
        return open(g_p, encoding="utf-8", errors="replace").read(), res
    finally:
        shutil.rmtree(work, ignore_errors=True)


def first_layer_moves(gcode):
    """[(feature, (x0, y0), (x1, y1), object label)] of the first layer's extrusions (arcs as chords).  Bambu prints
    each object's brim inside that object's `; start printing object, unique label id: N` block."""
    out, feat, x, y, layer, label = [], "", None, None, 0, None
    for line in gcode.splitlines():
        if line.startswith("; CHANGE_LAYER"):
            layer += 1
            if layer >= 2:
                break
            continue
        if line.startswith("; FEATURE:"):
            feat = line.split(":", 1)[1].strip()
            continue
        if line.startswith("; start printing object, unique label id:"):
            label = line.rsplit(":", 1)[1].strip()
            continue
        if line.startswith("; stop printing object"):
            label = None
            continue
        if not line.startswith(("G0", "G1", "G2", "G3")):
            continue
        a = {t[0]: t[1:] for t in line.split(";")[0].split()[1:] if t[:1] in "XYE"}
        try:
            nx = float(a["X"]) if "X" in a else x
            ny = float(a["Y"]) if "Y" in a else y
            e = float(a.get("E", 0) or 0)
        except ValueError:
            continue
        if layer == 1 and e > 0 and x is not None and (nx, ny) != (x, y):
            out.append((feat, (x, y), (nx, ny), label))
        x, y = nx, ny
    return out


def brim_report(moves, footprints, line_w):
    """Per part: brim present, its width, the parts its brim runs into, and how much of its ring is missing (cut off by
    parts next to it); and the groups of parts whose brims join into one sheet.  A brim belongs to the part whose walls
    its object label block prints (else, unlabelled, to the nearest part)."""
    votes = {}
    for f, a, b, label in moves:
        if label is None or f.lower() == "brim":
            continue
        mid = Point((a[0] + b[0]) / 2, (a[1] + b[1]) / 2)
        n = min(footprints, key=lambda k: footprints[k].distance(mid))
        votes.setdefault(label, {}).setdefault(n, 0)
        votes[label][n] += 1
    owner = {lab: max(v, key=v.get) for lab, v in votes.items()}
    near = {n: [] for n in footprints}
    for f, a, b, label in moves:
        if f.lower() != "brim":
            continue
        seg = LineString([a, b])
        n = owner.get(label) or min(footprints, key=lambda k: footprints[k].distance(seg))
        near[n].append((seg, footprints[n].distance(seg)))
    out, polys = {}, {}
    for n, segs in near.items():
        if not segs:
            out[n] = {"brim": False}
            continue
        polys[n] = unary_union([s.buffer(line_w / 2) for s, _ in segs])
        out[n] = {"brim": True, "width": round(max(dd for _, dd in segs) + line_w / 2, 1)}
    all_brims = unary_union(list(polys.values())) if polys else Polygon()
    for n in polys:
        others = {m: fp for m, fp in footprints.items() if m != n}
        # a part with no brim of its own (a part with one shares the sheet: reported as joined brims)
        out[n]["runs_into"] = sorted(m for m, fp in others.items()
                                     if m not in polys and polys[n].distance(fp) < RUNS_INTO)
        # the ring the brim would fill at its own width, all round, where no other part stands; what no brim covers
        # there was cut off by the parts next to it
        # outside the part only: an outer brim leaves the part's holes empty
        w = out[n]["width"]
        outline = unary_union([Polygon(g.exterior) for g in pieces(footprints[n])])
        ring = outline.buffer(0.8 * w).difference(outline.buffer(line_w))
        if others:
            ring = ring.difference(unary_union([fp.buffer(1.0) for fp in others.values()]))
        missing = ring.difference(all_brims.buffer(line_w))
        cut_by = sorted(m for m, fp in others.items() if fp.distance(missing) < w) if not missing.is_empty else []
        if ring.area and missing.area > 0.15 * ring.area and cut_by:
            out[n]["cut_short"] = round(missing.area / ring.area, 2)
            out[n]["cut_by"] = cut_by
    groups = []
    for sheet in pieces(unary_union([p.buffer(0.1) for p in polys.values()])):
        members = sorted(n for n, p in polys.items() if p.intersects(sheet))
        if len(members) > 1:
            groups.append(members)
    return out, groups


def draw_layer(moves, path, scale=8):
    from PIL import Image, ImageDraw
    xs = [c for _, a, b, _ in moves for c in (a[0], b[0])]
    ys = [c for _, a, b, _ in moves for c in (a[1], b[1])]
    x0, y0, x1, y1 = min(xs) - 3, min(ys) - 3, max(xs) + 3, max(ys) + 3
    img = Image.new("RGB", (int((x1 - x0) * scale), int((y1 - y0) * scale)), "white")
    d = ImageDraw.Draw(img)
    col = {"brim": (220, 30, 30), "outer wall": (30, 30, 200), "inner wall": (120, 120, 220),
           "bottom surface": (200, 180, 90), "gap infill": (90, 160, 90)}
    for f, a, b, _ in moves:
        d.line([((a[0] - x0) * scale, (y1 - a[1]) * scale), ((b[0] - x0) * scale, (y1 - b[1]) * scale)],
               fill=col.get(f.lower(), (150, 150, 150)), width=2)
    img.save(path)


# ---------------------------------------------------------------- report
def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("project")
    ap.add_argument("--plate", type=int, required=True)
    ap.add_argument("--slice", action="store_true", help="also slice the plate with Bambu Studio's CLI")
    ap.add_argument("--bambu", help="Bambu Studio executable (default: $BAMBU_STUDIO, then the usual places)")
    ap.add_argument("--out", default=".", help="where --slice writes plate_N_layer1.png (default: here)")
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args(argv)

    proj, parts = plate_parts(a.project, a.plate)
    S = proj.settings
    layer_h = num(S.get("layer_height"), 0.2)
    colours = as_list(S.get("filament_colour", []))
    fil_ids = as_list(S.get("filament_settings_id", []))
    line_w = num(S.get("initial_layer_line_width"), 0.5) or 0.5

    rows, foot = [], {}
    names = {}
    for o, pname, mesh in parts:
        label = o["name"] if sum(1 for oo, _, _ in parts if oo["name"] == o["name"]) == 1 else \
            "%s (id %s)" % (o["name"], o["id"])
        geo, base = analyse_part(mesh, layer_h)
        slot = int(o["settings"].get("extruder", 1))
        lo, hi = mesh.bounds
        row = {"name": label, "object_id": o["id"], "size": [round(float(v), 2) for v in hi - lo],
               "center": [round(float(v), 1) for v in (lo[:2] + hi[:2]) / 2],
               "filament": slot, "filament_preset": fil_ids[slot - 1] if slot <= len(fil_ids) else None,
               "colour": colours[slot - 1] if slot <= len(colours) else None,
               "brim_type": setting(o, proj, "brim_type", "auto_brim"),
               "brim_width": num(setting(o, proj, "brim_width", 5)),
               "brim_object_gap": num(setting(o, proj, "brim_object_gap", 0.1)),
               "support": num(setting(o, proj, "enable_support", 0)) > 0, **geo}
        rows.append(row)
        foot[label] = base
        names[label] = row

    # where each part prints alone: above every other part's top
    for r in rows:
        others = [x["height"] for x in rows if x is not r]
        top_other = max(others) if others else 0.0
        r["alone_above_z"] = round(top_other, 1) if r["height"] > top_other + 1 else None

    gaps = []
    labels = list(foot)
    for i in range(len(labels)):
        for j in range(i + 1, len(labels)):
            d = foot[labels[i]].distance(foot[labels[j]])
            if d < 10:
                gaps.append({"a": labels[i], "b": labels[j], "gap": round(d, 2)})
    gaps.sort(key=lambda g: g["gap"])

    sliced = None
    if a.slice:
        exe = find_bambu(a.bambu)
        if not exe:
            fail("--slice: no Bambu Studio executable found (pass --bambu PATH or set BAMBU_STUDIO)")
        gcode, res = slice_plate(a.project, a.plate, exe)
        moves = first_layer_moves(gcode)
        brims, sheets = brim_report(moves, foot, line_w)
        png = os.path.join(a.out, "plate_%d_layer1.png" % a.plate)
        os.makedirs(a.out, exist_ok=True)
        draw_layer(moves, png)
        sp = (res.get("sliced_plates") or [{}])[0]
        m = re.search(r"total estimated time: ([^;\n]+)", gcode)
        sliced = {"result": res.get("error_string"), "time": m.group(1) if m else None,
                  "seconds": sp.get("main_predication"),
                  "filament_g": {f["id"]: round(f.get("main_used_g", 0), 2) for f in sp.get("filaments", [])},
                  "layer1_png": os.path.abspath(png), "brims": brims, "joined_brims": sheets}
        for r in rows:
            r["slice"] = brims.get(r["name"], {"brim": False})

    flags = []
    for r in rows:
        n = r["name"]
        tall = r["slenderness"] and r["slenderness"] >= TALL_RATIO and r["height"] >= 15
        s = r.get("slice")
        if tall:
            has = s.get("brim") if s is not None else r["brim_type"] in ("outer_only", "outer_and_inner", "inner_only")
            flags.append("%s: %.0f mm tall on %.0f mm2 of bed (height/sqrt(contact) %.1f)%s: a nozzle bump can knock "
                         "it over; %s" % (
                             n, r["height"], r["contact_mm2"], r["slenderness"],
                             ", alone above z=%.0f" % r["alone_above_z"] if r["alone_above_z"] else "",
                             "keep its brim" if has else "give it a brim (outer_only, 8 mm, gap 0)"))
        if r["contact_mm2"] < SMALL_CONTACT and not tall:
            flags.append("%s: small bed contact (%.0f mm2)" % (n, r["contact_mm2"]))
        if r["contact_width"] and r["contact_width"] < 2.5 and r["contact_mm2"] < 200:
            flags.append("%s: rests on a strip ~%.1f mm wide: ends can lift" % (n, r["contact_width"]))
        if r["floating"]:
            f0 = r["floating"][0]
            flags.append("%s: %d island(s) start in mid-air (first at z=%.1f, %.1f mm2): %s" % (
                n, len(r["floating"]), f0["z"], f0["area"],
                "support is enabled for it" if r["support"] else "needs support (enable_support is off)"))
        big = [o for o in r["overhangs"] if o["area"] >= 20 and o["width"] >= 3]
        if big:
            o = big[0]
            flags.append("%s: %.0f mm2 printed over nothing at z=%.1f (~%.1f mm wide): %s" % (
                n, o["area"], o["z"], o["width"], "support is enabled for it" if r["support"]
                else "bridge/overhang without support, check the underside"))
        if s is not None:
            if s.get("runs_into"):
                flags.append("%s: its brim runs into %s (they fuse on the first layer)" % (n, ", ".join(s["runs_into"])))
            if s.get("cut_short"):
                flags.append("%s: its brim is cut short (%.0f%% of the ring missing)%s: move the part%s away" % (
                    n, 100 * s["cut_short"], " next to " + ", ".join(s["cut_by"]) if s.get("cut_by") else "",
                    "s" if len(s.get("cut_by", [])) > 1 else ""))
            if tall and not s.get("brim"):
                flags.append("%s: the slicer gave it no brim" % n)
    if sliced:
        for members in sliced["joined_brims"]:
            flags.append("brims join into one sheet: %s (fine when meant; peel the parts apart after)" % ", ".join(members))
    joined = [set(m) for m in sliced["joined_brims"]] if sliced else []
    for g in gaps:
        if g["gap"] < GAP_WARN and not any({g["a"], g["b"]} <= s for s in joined):
            flags.append("%s / %s: %.1f mm apart on the first layer" % (g["a"], g["b"], g["gap"]))
    slots = sorted({(r["filament"], r["colour"], r["filament_preset"]) for r in rows})
    report = {"project": os.path.abspath(a.project), "plate": a.plate, "printer": S.get("printer_settings_id"),
              "process": S.get("print_settings_id"), "layer_height": layer_h,
              "filaments": [{"slot": s, "colour": c, "preset": p} for s, c, p in slots],
              "parts": rows, "first_layer_gaps": gaps, "slice": sliced, "flags": flags}

    if a.json:
        print(json.dumps(report, indent=1))
        return 0
    print("%s  plate %d  (%s, %s)" % (os.path.basename(a.project), a.plate, report["printer"], report["process"]))
    for f in report["filaments"]:
        print("filament slot %d: %s %s" % (f["slot"], f["preset"], f["colour"]))
    print()
    print("%-22s %-20s %6s %7s %5s %9s %9s %8s %4s %s" % ("part", "size mm", "contact", "h/sqrtA", "pcs",
                                                          "thinnest", "overhang", "alone>", "supp", "brim"))
    for r in rows:
        brim = "%s %g" % (r["brim_type"], r["brim_width"]) if r["brim_type"] != "no_brim" else "none"
        if r.get("slice") is not None:
            s = r["slice"]
            brim += " -> %s" % ("brim %.1f mm" % s["width"] if s.get("brim") else "no brim")
        print("%-22s %-20s %6.0f %7s %5d %5.0f@%-3.0f %7.0f %8s %4s %s" % (
            r["name"][:22], "x".join("%.1f" % v for v in r["size"]), r["contact_mm2"],
            r["slenderness"] if r["slenderness"] is not None else "-", r["contact_pieces"],
            r["thinnest_mm2"], r["thinnest_z"], r["overhang_total_mm2"],
            "z%.0f" % r["alone_above_z"] if r["alone_above_z"] else "-", "on" if r["support"] else "off", brim))
    print("  (contact: mm2 at z=%.1f; pcs: separate pieces there; thinnest: mm2@z, 1 mm from bottom and top; overhang: mm2 printed "
          "over nothing beyond %.1f mm; alone>: prints alone above this z; supp: enable_support; brim: setting -> "
          "slice, width approximate)" % (FIRST_Z, OVERHANG_TOL))
    if gaps:
        print("\nfirst-layer gaps under 10 mm: " + "; ".join("%s/%s %.1f" % (g["a"], g["b"], g["gap"]) for g in gaps))
    if sliced:
        print("\nsliced: %s, %s, %s; first layer drawn to %s" % (
            sliced["result"], sliced["time"],
            ", ".join("slot %s %.1f g" % (k, v) for k, v in sliced["filament_g"].items()), sliced["layer1_png"]))
    else:
        print("\nnot sliced: auto_brim's choice per part is unknown (run with --slice to see it)")
    print("\nflags:" if flags else "\nflags: none")
    for f in flags:
        print("  - " + f)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except B.Fail as e:
        fail(str(e))
