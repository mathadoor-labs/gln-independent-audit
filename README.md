# Independent Audit of `constantterm/gln` (`v1.1.0`): Complete 29-Headline Statement-Faithfulness Closure, Three-Way Cross-Audit Reconciliation, Live Lean 4.34.1 Kernel Forensics, and 649-File RH Cone Certification

[![DOI (Concept — Always Latest)](https://zenodo.org/badge/DOI/10.5281/zenodo.25795464.svg)](https://doi.org/10.5281/zenodo.25795464)
[![Zenodo v1.0.0](https://img.shields.io/badge/Zenodo%20v1.0.0-10.5281%2Fzenodo.25795465-blue.svg)](https://doi.org/10.5281/zenodo.25795465)
[![PBOM Standard (Concept DOI)](https://img.shields.io/badge/PBOM%20Standard-10.5281%2Fzenodo.25561538-teal)](https://doi.org/10.5281/zenodo.25561538)
[![PBOM v1.2.0 CI](https://img.shields.io/badge/PBOM-v1.2.0%20Draft%202020--12-blue)](schemas/pbom_schema_v1_2.json)
[![Checkers: 7/7 PASS](https://img.shields.io/badge/Cone%20Checkers-7%2F7%20PASS%20(incl.%20con--ron%20%26%20nanoda)-brightgreen)](manifests/GLN_RIEMANN_MULTI_CHECKER_CERT.json)
[![Lean v4.34.1 Certs: 14/14](https://img.shields.io/badge/Lean%20v4.34.1%20Certs-14%2F14%200%20sorry-brightgreen)](lean_certs/ToGLAndEpsilonWitnessCert.lean)
[![License: Apache-2.0 / CC-BY-4.0](https://img.shields.io/badge/License-Apache--2.0%20%2F%20CC--BY--4.0-green)](LICENSE)
[![Third-Party Lean: 0](https://img.shields.io/badge/Third--Party%20.lean%20Files-0%20Redistributed-brightgreen)](ATTRIBUTION.md)

> **Strict Three-Layer Attribution & Zero Third-Party Redistribution Notice:** This repository distributes **zero** third-party `.lean` source files from `constantterm/gln`, `AndrewVSutherland/alpoge-anon-claude`, or `lsernau/abc-lean` (`0 B` mutated upstream). All classical mathematics (Layer 1) and upstream Lean 4 formal proofs (Layer 2) belong strictly to their respective authors. The two standalone `.lean` files under [`lean_certs/`](lean_certs/) (`ToGLAndEpsilonWitnessCert.lean` and `glmeas_section_scoping_probe.lean`) are original Layer 3 Apache-2.0 verification certificates authored for this audit. This release complements concurrent verification work by Andrew V. Sutherland ([`math.mit.edu/~drew/gln/`](https://math.mit.edu/~drew/gln/)), `@LostInIntrospection` ([Issue #179](https://github.com/constantterm/gln/issues/179), [`lean4export-dag`](https://github.com/LostInIntrospection/lean4export-dag)), `@Anuja-Khatri` ([Issue #235](https://github.com/constantterm/gln/issues/235), [`consilience-gln-statement-map`](https://github.com/Anuja-Khatri/consilience-gln-statement-map)), and `@itzikgolo` (Issue #235 Dec 31 comments).

---

## What Is New in `v1.1.0` (Preserving All `v1.0.0` Measurements)

1. **Upgraded LIFO / Unicode / `_root_.` & Polarity Analyzer + `29/29` Three-Way Cross-Reconciliation:**
   - [`scripts/01_gln_statement_faithfulness_auditor_v1_1.py`](scripts/01_gln_statement_faithfulness_auditor_v1_1.py) tracks a true LIFO `namespace`/`section`/`noncomputable section`/`end` stack (`0` stack errors, depth `0`), Unicode identifiers (`160/160`), `_root_.` prefixes (`5/5`; `L11061` `class Smith` $\to$ `GaussianFoundations.Places.Smith`, `L11039` $\to$ `GaussianFoundations.Lin.Place`), and `deriving` instances: **`5,231 / 5,231` (`100.00%`)** declaration resolution (`5,202 + 29`) and **`521 / 521` (`100.00%`) `comparator.json` non-proof recall** (`518` explicit + `3` `deriving`).
   - [`manifests/V11_THREE_WAY_RECONCILIATION_29.json`](manifests/V11_THREE_WAY_RECONCILIATION_29.json) aligns all `29` `Results.*` headlines across `mathadoor-labs` (`v1.0.0` $\to$ `v1.1.0`), `#179` (`@LostInIntrospection` Stage 2 DuckDB), and `#235` (`@Anuja-Khatri`): **`28/29`** exact direct-name match, **`29/29`** exact `IsLocalLanglandsData` guard match (`15 == 15`), and a proved two-sided methodological delta (implicit typeclass/dot-notation on `17/29` headlines vs. Lean 4's `Prop`-valued `structure` constructor barrier on `12/29` headlines).

2. **Complete `29/29` Self-Contained Verbatim Statement-Fidelity Catalog & `8.68×` Bimodal Cone Map:**
   - Building directly on `@LostInIntrospection`'s `15` verbatim headlines (`#179`, `0` overlap), [`manifests/V11_REMAINING14_VERBATIM_AUDIT.json`](manifests/V11_REMAINING14_VERBATIM_AUDIT.json) audits the remaining `14` `Results.*` headlines (`1` `faithful_to_classical` on `p_curvature_theorem`, `11` `faithful_with_scope_caveat` incl. `arthurForm` local unramified Arthur-parameter Ramanujan clarification, `2` `faithful_to_stated_abstraction`) and resolves the `Results.shtukas_definition` (`L37755`) discrepancy to `non_standard_requires_expert_review`. Table 4 of the monograph assembles the unified `29/29` canonical catalog (`14` `faithful_to_classical` + `11` `faithful_with_scope_caveat` + `3` `faithful_to_stated_abstraction` + `1` `non_standard_requires_expert_review` = `29`) with an explicit rubric-alignment note.
   - [`manifests/V11_PER_HEADLINE_CONE_SIZES.json`](manifests/V11_PER_HEADLINE_CONE_SIZES.json) maps exact minimal cones for all `29` headlines: `6` Tier-1 headlines (`1,955–8,340` files; `Results.periodRings` at `8,340` files is the sole full headline with `0` overlap with the `649`-file RH cone) separated by an **`8.68×` cliff** from `23` Tier-2 headlines (`72,423–125,262` files).

3. **Live `37,779`-Line Lean `v4.34.1` Kernel Forensics + `14/14` Zero-`sorry` Theorems Answering All 5 `#235` Questions & 3 Reading Notes:**
   - [`lean_certs/ToGLAndEpsilonWitnessCert.lean`](lean_certs/ToGLAndEpsilonWitnessCert.lean): **`14/14` zero-`sorry`, zero-`native_decide` theorems** (standard axioms `{propext, Classical.choice, Quot.sound}` only) verified against pinned Mathlib `d13f23b7` (`PBOM_GLN_AUDIT_V1_1_v1_2.json`, `tree_sha256` `c99534efffbcaaed...`).
   - Full-file live elaboration of all `37,779` lines (`19,401` kernel constants, [`manifests/V11_GLMEAS_LEAN_PROBE.txt`](manifests/V11_GLMEAS_LEAN_PROBE.txt)): **`0` uses of `Units.instMeasurableSpace` (`0` instance diamonds)**, `1` use of `SymplecticTransfer.glMeas` (`AutomorphicRepresentationsGL.intN`), section-scoped `attribute [-instance]` (`5` sites), and formal proof `borel_GL_eq_units_instMeasurableSpace`.
   - **Q1 (`hasse_weil_smooth_proper`):** Credits `@Anuja-Khatri` (projective `HasseWeilSerre` `L24290`) and `@itzikgolo` (`Complete.GoodReduction`/`Proper.GoodReduction`), adds `Chow.TensorResult` (`L26430`), `ProperChow.Result` (`L26957`, removing `IsPeriodic`), and `FiniteType.Whole` (`L35320`), isolating the exact `2` projective-only omissions (`hodge` & integral-model Lefschetz counting).
   - **Q2 (`IsLocalLanglandsData`):** `12` direct headlines (`15` clauses) + `2` 1-hop + `1` 2-hop + `5` `type_of%` aliases; sole existential witness `Results.words` $\to$ `LocalCorrespondence.LLC` (`L8289`).
   - **Q3 (`55/55` `Classical.epsilon` catalog, [`manifests/V11_EPSILON_55_CATALOG.json`](manifests/V11_EPSILON_55_CATALOG.json)):** `54/55` reached (`ShtukaTheory.complete` `L27841` and `GalRep.frame` `L28265` reached by `shtukas_definition`; `satR` `L6226` unreached); `13` Tier A (`7` Lean-proved incl. all `3/3` `toGL` call sites & `centralCharacterNegOne` $c=\pm 1$), `38` Tier B, and `4` honest Tier C flags (`Motives.average`, `Chow.oneInt`, `AlgebraicPrime.frob`, `GalRep.frame`).
   - **Q5 (`Cover.Compl` `L29052`):** Credits `@itzikgolo`'s `Cover.completion_unique` and proves `cover_compl_red_eq_transport` (`0 sorry`) over the unique 4-hop chain to `red_eq` (`L29260`).
   - **Reading Notes 1–3:** Exact `916` `attribute [-instance]` / `42` instances (`1,995` removals), `429 + 87 = 516` `sorry`s, shadowed bare names (`397` reached / `694` full-file), and `𝕂`/`𝕎` `hygiene false` (`L18091, L18093`) proved `100%` benign (`2` lines `L18112, L18114`, `0` unintended captures).

4. **Preserved `v1.0.0` Verified Baseline (`constantterm/gln@9924a353b78b`):**
   - Complete `129,497`-file DAG (`100.00%` reachability, `16,369,610` non-empty LOC, `1` comment-only line, `0/12` static anti-cheat hits outside `Challenge.lean`), three-way git-blob lineage (`9/9` Lake pins & `4` exact blobs with `alpoge-anon-claude`), and `7/7` multi-checker certification of the `649`-file RH cone (`74,580` LOC, `1,410.66 MB` export, `118,226 = 118,222 + 4` decls, `con-ron --verified` `96.22s`, Rust `nanoda_bin` `136.89s`, PBOM `0e7907628efdf9c8...`).

---

## One-Command Independent Verification

```bash
sha256sum -c SHA256SUMS.txt && python3 scripts/verify_v1_1_paper_numbers.py --require-cert
```

## Citation

Please cite the **Zenodo Concept DOI** (`10.5281/zenodo.25795464`), which always resolves to the latest version (see [`CITATION.cff`](./CITATION.cff)):

```bibtex
@misc{aksoy2026glnaudit,
  author       = {Aksoy, Kas{\i}m Emre},
  title        = {Independent Audit of constantterm/gln (v1.1.0): Complete 29-Headline Statement-Faithfulness Closure, Three-Way Cross-Audit Reconciliation, Live Lean 4.34.1 Kernel Forensics, and Multi-Checker Certification of Its 649-File Riemann Hypothesis Cone},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  version      = {1.1.0},
  doi          = {10.5281/zenodo.25795464},
  url          = {https://doi.org/10.5281/zenodo.25795464},
  note         = {Concept DOI (always resolves to latest release); Version 1.0.0 archival record: 10.5281/zenodo.25795465}
}
```

## Licensing & Attribution
- **Exposition (`paper/`):** `CC-BY-4.0`
- **Audit Scripts, Original Layer-3 Lean Certificates (`lean_certs/`), Manifests, Schemas, & CI:** `Apache-2.0`
- **Upstream Attribution:** Preserved verbatim in [`ATTRIBUTION.md`](ATTRIBUTION.md) and [`NOTICE`](NOTICE).
