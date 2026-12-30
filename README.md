# Independent Audit of `constantterm/gln`: Statement-Faithfulness Stratification, Forensic Cross-Lineage Analysis, and Multi-Checker Certification of Its 649-File Riemann Hypothesis Cone

[![DOI (Concept — Always Latest)](https://zenodo.org/badge/DOI/10.5281/zenodo.25795464.svg)](https://doi.org/10.5281/zenodo.25795464)
[![Zenodo v1.0.0](https://img.shields.io/badge/Zenodo%20v1.0.0-10.5281%2Fzenodo.25795465-blue.svg)](https://doi.org/10.5281/zenodo.25795465)
[![PBOM Standard (Concept DOI)](https://img.shields.io/badge/PBOM%20Standard-10.5281%2Fzenodo.25561538-teal)](https://doi.org/10.5281/zenodo.25561538)
[![PBOM v1.2.0 CI](https://img.shields.io/badge/PBOM-v1.2.0%20Draft%202020--12-blue)](schemas/pbom_schema_v1_2.json)
[![Checkers: 7/7 PASS](https://img.shields.io/badge/Cone%20Checkers-7%2F7%20PASS%20(incl.%20con--ron%20%26%20nanoda)-brightgreen)](manifests/GLN_RIEMANN_MULTI_CHECKER_CERT.json)
[![License: Apache-2.0 / CC-BY-4.0](https://img.shields.io/badge/License-Apache--2.0%20%2F%20CC--BY--4.0-green)](LICENSE)
[![Zero Upstream Lean Redistribution](https://img.shields.io/badge/Upstream%20.lean%20Files-0%20Redistributed-brightgreen)](ATTRIBUTION.md)

> **Strict Three-Layer Attribution & Zero-Redistribution Notice:** This repository distributes **zero** `.lean` source files from `constantterm/gln`, `AndrewVSutherland/alpoge-anon-claude`, or `lsernau/abc-lean`. All mathematical theorems (Layer 1) and upstream Lean 4 formal proofs (Layer 2) belong strictly to their respective authors under their original licenses. This repository contains solely original audit scripts, statement-faithfulness maps, PBOM v1.2.0 provenance manifests, multi-checker verification certificates, and exposition (Layer 3). It complements concurrent verification records at [`math.mit.edu/~drew/gln/`](https://math.mit.edu/~drew/gln/) and community analyses on `constantterm/gln`.

---

## Key Verified Findings (`constantterm/gln@9924a353b78b`)

1. **Complete 129,497-File Repository DAG & Anti-Cheat Audit:**
   - **Scale:** `129,497` `.lean` files (`16,369,610` non-empty LOC; `1.153 GiB`); literally **`1`** comment-only line across the entire repository (`16,369,609` non-comment LOC).
   - **100.00% Solution Reachability:** Every non-`Challenge.lean` file (`129,496 / 129,496`, `16,343,441` LOC, BFS depth `47`, longest path `288` edges) is transitively imported by `Results.All`.
   - **Refutation of Dead-Code Hypothesis:** `AbcConjecture/` (`5,183` files) and `ZilberPink/` (`939` files) have zero token hits in `Challenge.lean` yet are load-bearing dependencies imported by `154` and `97` cross-directory edges from `AbelianVarieties/`.
   - **0/12 Static Anti-Cheat Hits:** Zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `@[implemented_by]`, `@[extern]`, `debug.skipKernelTC`, `@[csimp]`, `partial def`, `unsafeCast`, or `addDeclWithoutChecking` across all `129,496` solution files (`516` `sorry` placeholders reside strictly in `Challenge.lean`).

2. **Three-Stratum Statement-Faithfulness Stratification of All 29 `Results.*` Targets:**
   - `Challenge.lean` (`37,779` lines, `1.838 MiB`, `643` `new_file` sections [`641` bare + `2` named]) is `98.89%` custom non-Mathlib interface definitions (`5,136` pre-`Results` declarations, `689` structures, `0` axioms, `0` `:= True` defs); `0/29` `Results.*` targets stand solely on Mathlib without custom definitions (`9–584` transitive custom defs across the `22` direct theorems, exact statistical median `215`; `7` `type_of%` alias/conjunction wrappers).
   - **Stratum I (Pure / Near-Pure Mathlib Classical Anchors):** `_root_.RiemannHypothesis` (`Challenge.lean` L37637), `PCurvatureTheory.Grothendieck` (`L35722–35748`, `27` lines over pure Mathlib `Polynomial`/`PowerSeries`/`IsAlgebraic`), and `Quarter.EigenvaluesAreAlgebraic` (`L24885–24899`, `15` lines over `UpperHalfPlane`, `Gamma0 N`, `DirichletCharacter`, `Laplacian`, `IsAlgebraic`).
   - **Stratum II (Verified Scope Boundaries):** `LocalCorrespondence.LLC` (`L8273–8292`) proves existence + Henniart uniqueness (non-vacuity of the universal `IsLocalLanglandsData` guard); smooth projective `IsVariety` (`L9620`) is explicitly distinguished from general `IsSmoothProper` (`L26086`, `L26765`).
   - **Stratum III:** `12` deep custom interface stacks (`86–584` transitive custom defs) plus `3` compact custom-interface declarations (`9–90` defs) mapped for specialist review (`2 + 2 + 3 + 12 + 3 = 22` direct + `7` aliases = `29`).

3. **Three-Way Cryptographic Cross-Lineage Comparison (`129,497 × 100,752 × 2,515` blobs):**
   - `constantterm/gln@9924a353b78b` shares **exact Lean `v4.34.1`**, **`9/9` bit-identical `lake-manifest.json` package commits** (including Mathlib `d13f23b7`), and **`4` substantive bit-identical `.lean` git blobs** (`SerreUniformityQuestion.lean`, `OpenImmersion.lean`, `AffineOpens.lean`, `Crossing.lean`) with `AndrewVSutherland/alpoge-anon-claude@d4095ece07ab` (`0/9` pins and `0` blobs with `lsernau/abc-lean`).

4. **649-File Minimal RH Cone (`0.50%`, `-99.50%`) — Workstation Build, 7/7 Multi-Checker Replay (incl. `con-ron` & `nanoda_bin`), & PBOM v1.2.0 Seal:**
   - Root: `GaussianModel.Foundations.RiemannHypothesisAndCodes` (`649` upstream files, `74,580` LOC, BFS depth `13`, longest path `32` edges — `26.36%` fewer LOC and `53.57%` shallower than `lsernau/abc-lean`'s `542`-file `Theorems.Riemann`).
   - **Complementary Cone Splitting:** Whereas monolithic `99.7 GB` export checks hit `con-ron`'s `arena: expr constructor at capacity` ceiling at 69% of declarations (`math.mit.edu/~drew/gln/`), isolating this `1,410.66 MB` minimal cone allows all `7/7` independent checkers—including `con-ron --verified` (`96.22s`) and Rust `nanoda_bin` (`136.89s`, disabled by default via `comparator.json`'s `enable_nanoda: false`)—to complete on a single `64 GiB` workstation (`0 MiB` GPU VRAM).
   - **Local From-Scratch Build (`v4.34.1`, `0 MiB` GPU VRAM):** `lake exe cache get` (`2.34s`), `lake build` (`264.67s`, `7,588.35 MiB` RSS), `0 B` mutated on `constantterm/gln@9924a353b78b`.
   - **7/7 Independent Multi-Checker Certification (`118,226` exported declarations = `118,222` non-`quot` + `4` `quot`, NDJSON `1,410.66 MB`, SHA-256 `18e1d51d8d4206b6...`, total `1,937.36s`):**
     - `lean4 v4.34.1`: **PASS** (`3.04s`, exact `_root_.RiemannHypothesis` identity + all 5 pure-Mathlib targets `riemann`, `hecke`, `hecke_ideles`, `hecke_line`, `primeSums`; standard axioms `{propext, Classical.choice, Quot.sound}` only)
     - `leanchecker --fresh` (`v4.34.1` whole closure): **PASS** (`1,228.70s`, `8,964.64 MiB`)
     - `leanchecker --from-export` (`v4.36.0`): **PASS** (`189.97s`, `2,047.86 MiB`)
     - `leanchecker-paranoid --from-export` (`v4.36.0`): **PASS** (`237.77s`, `2,375.48 MiB`)
     - **Rust `nanoda_bin` (`num_threads=1`, exercising the Rust kernel disabled by `enable_nanoda: false`):** **PASS** (`136.89s`, `1,414.61 MiB`)
     - `con-leche --verified`: **PASS** (`44.77s`, exact `118,222` non-`quot` parity)
     - `con-ron --verified`: **PASS** (`96.22s`, exact `118,222` non-`quot` parity)
   - **PBOM v1.2.0 Live Seal (`manifests/pbom_cone_gln_riemann_v1_2.json`):** `650` hashed files (`649` upstream + `AuditCheck.lean`), `74,591` LOC, `tree_sha256 = 0e7907628efdf9c8...`, **0** JSON Schema Draft 2020-12 errors, **0/12** static anti-cheat hits, `CLEAN` vacuity, structured three-layer `upstream_mathematical_lineage`.

---

## One-Command Independent Verification

```bash
sha256sum -c SHA256SUMS.txt && python3 scripts/verify_gln_paper_numbers.py --require-cert
```

## Citation

To always resolve to the latest version of this audit monograph and artifact bundle, please cite the **Zenodo Concept DOI** (`10.5281/zenodo.25795464`); for exact archival reproducibility of release `v1.0.0`, reference version DOI `10.5281/zenodo.25795465` (see [`CITATION.cff`](./CITATION.cff)):

```bibtex
@misc{aksoy2026glnaudit,
  author       = {Aksoy, Kas{\i}m Emre},
  title        = {Independent Audit of constantterm/gln: Statement-Faithfulness Stratification of All 29 Headline Theorems, Forensic Cross-Lineage Analysis, and Multi-Checker Certification of Its 649-File Riemann Hypothesis Cone in Lean 4},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  version      = {1.0.0},
  doi          = {10.5281/zenodo.25795464},
  url          = {https://doi.org/10.5281/zenodo.25795464},
  note         = {Concept DOI (always resolves to latest release); Version 1.0.0 DOI: 10.5281/zenodo.25795465}
}
```

## Licensing & Attribution
- **Exposition (`paper/`):** `CC-BY-4.0`
- **Audit Scripts, Manifests, Schemas, & CI (`scripts/`, `manifests/`, `schemas/`, `.github/`):** `Apache-2.0`
- **Upstream Attribution:** Preserved verbatim in [`ATTRIBUTION.md`](ATTRIBUTION.md) and [`NOTICE`](NOTICE).
