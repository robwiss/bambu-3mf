# Test fixtures

Calibration projects from Bambu Studio's own repository
([bambulab/BambuStudio](https://github.com/bambulab/BambuStudio), commit
`e80c5de18619d4a242c687fe2684c53fe4501ed9`), licensed AGPL-3.0 like this repository. They are unchanged copies.

| File | Source path | Saved by | Covers |
|---|---|---|---|
| `pa_pattern.3mf` | `resources/calib/pressure_advance/pa_pattern.3mf` | Bambu Studio 01.07.03.04 | A1 mini (N1), per-layer custom G-code |
| `auto_pa_line_single.3mf` | `resources/calib/pressure_advance/auto_pa_line_single.3mf` | Bambu Studio 02.00.02.01 | A1, 4 objects with per-object settings and modifier parts |
| `auto_pa_line_dual.3mf` | `resources/calib/pressure_advance/auto_pa_line_dual.3mf` | Bambu Studio 02.00.02.01 | H2D dual nozzle, manual filament map, 8 objects with settings and modifiers |
| `auto_pa_line_single_all.3mf` | `resources/calib/pressure_advance/auto_pa_line_single_all.3mf` | Bambu Studio 02.07.01.02 | H2S, 34 objects with settings and modifiers |

CI (`.github/workflows/selftest.yml`) runs `scripts/bambu3mf.py selftest` on every file here. Only add files you
may redistribute; MakerWorld downloads (`fetch-corpus`) are not.
