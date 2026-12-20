# bambu-3mf

[![selftest](https://github.com/robwiss/bambu-3mf/actions/workflows/selftest.yml/badge.svg?branch=main)](https://github.com/robwiss/bambu-3mf/actions/workflows/selftest.yml)

An agent skill (and plain command-line tools) for building, editing, inspecting, verifying and extracting
**Bambu Studio project `.3mf` files** without losing slicer settings.

Most 3MF writers (lib3mf, trimesh, CAD exporters) produce core-spec 3MF. Bambu Studio then drops the printer,
filament and process settings or rejects the file. This tool never writes a project from scratch: it copies a 3MF
that Bambu Studio saved for the target printer and filament, and replaces only the geometry and the settings you
change. Per-object settings, modifiers, painting, brim ears, variable layer height, text/SVG emboss, cut data and
colour changes are carried over, and every build is verified before it is written.

## Contents

| Path | Purpose |
|---|---|
| `SKILL.md` | Skill instructions for the agent: workflow, spec format, settings rules, format reference |
| `scripts/bambu3mf.py` | `inspect`, `extract`, `build`, `verify`, `selftest`, `match-colours`, `update-catalog`, `fetch-corpus` |
| `scripts/plate_check.py` | Likely print problems on a plate (bed contact, tall parts, overhangs, brims via Bambu's CLI) |
| `scripts/bambu_options.json` | Setting types, allowed values and groups, generated from Bambu Studio's source |
| `scripts/bambu_format.json` | Format constants, loader keys, tested versions and fingerprints of the Bambu code the script depends on |
| `scripts/bambu_filament_colours.json` | Official Bambu spool colours (for `match_filaments`) |
| `tests/fixtures/` | Small Bambu-saved calibration projects from Bambu Studio's repo, round-tripped by CI |

## Install

As a skill, clone it into your agent's skills folder, for example:

```sh
git clone https://github.com/robwiss/bambu-3mf ~/.claude/skills/bambu-3mf    # Claude Code
git clone https://github.com/robwiss/bambu-3mf ~/.agents/skills/bambu-3mf    # omp and other agents
```

Requirements:
- `bambu3mf.py`: Python 3.8+, standard library only.
- `plate_check.py`: numpy, trimesh and shapely; `--slice` also needs Bambu Studio installed (`$BAMBU_STUDIO` or
  `--bambu PATH` names the executable).

## Usage

```sh
python3 scripts/bambu3mf.py inspect  PROJECT.3mf             # profiles, filaments, plates, objects, settings, painting
python3 scripts/bambu3mf.py extract  PROJECT.3mf OUT --spec  # STLs + spec.json that rebuilds the project
python3 scripts/bambu3mf.py build    OUT/spec.json           # edit the spec first; writes only if verify passes
python3 scripts/bambu3mf.py verify   PROJECT.3mf
python3 scripts/plate_check.py PROJECT.3mf --plate 1 --slice
```

A spec names a Bambu-saved template, the output, project settings, plates and objects (STL, plate, position,
filament, per-object settings, modifiers). `SKILL.md` documents the full format. Always open and slice a result in
Bambu Studio before printing: `verify` proves the structure, not that Bambu accepts every value.

## Keeping up with Bambu Studio

Bambu Studio changes its project format and settings over time. When a new version appears:

```sh
python3 scripts/bambu3mf.py update-catalog                  # settings, format rules and new releases vs tested
python3 scripts/bambu3mf.py fetch-corpus ~/bambu-3mf-corpus # MakerWorld projects saved by the new version
python3 scripts/bambu3mf.py selftest ~/bambu-3mf-corpus/*.3mf
python3 scripts/bambu3mf.py update-catalog --write [--accept-format]   # after reviewing any format changes
python3 scripts/bambu3mf.py selftest NEW_FILES... --record  # add the version to the tested list
```

`fetch-corpus` finds the oldest Bambu Studio release newer than the newest tested version, searches MakerWorld
uploads since that release for a list of feature terms, picks a varied set (printers, plate and filament counts,
features), downloads them and keeps only files saved by that version or newer. Each file is listed in the
folder's `manifest.json`. Downloading requires a MakerWorld login: set `MAKERWORLD_TOKEN` to the `token` cookie of
a logged-in makerworld.com browser session, or pass `--firefox` to read it from Firefox. `--dry-run` shows the
picks without logging in; `--min-version`, `--any-version`, `--since`, `--keyword` and `--count` change the
selection.

The corpus is not part of this repository: the files are other people's designs, so keep them local.

CI (`.github/workflows/selftest.yml`) runs `selftest` on `tests/fixtures/*.3mf` on every push and pull request,
with Python 3.8 and 3.13.

A weekly GitHub Action (`.github/workflows/release-check.yml`, also runnable by hand from the Actions tab) runs
`update-catalog` and opens an issue when Bambu Studio has a release newer than the newest tested version, with
the report and these steps as a checklist. Each release gets one issue. GitHub pauses scheduled workflows after
60 days without commits to the repository; re-enable it from the Actions tab.

## License

AGPL-3.0 (see `LICENSE`). The variable-layer-height code in `scripts/bambu3mf.py` is a port of Bambu Studio's
C++, and `scripts/bambu_format.json` holds excerpts of Bambu Studio's source; Bambu Studio is AGPL-3.0.
