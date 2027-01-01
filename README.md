# Independent Audit of `constantterm/gln` (`v1.2.0`): Complete 29-Headline Statement-Faithfulness Closure, Frame-Independence Verification, and Multi-Checker Certification of Seven Minimal Cones (1,129 Distinct Files)

[![DOI (Concept — Always Latest)](https://zenodo.org/badge/DOI/10.5281/zenodo.25795464.svg)](https://doi.org/10.5281/zenodo.25795464)
[![Zenodo v1.0.0](https://img.shields.io/badge/Zenodo%20v1.0.0-10.5281%2Fzenodo.25795465-blue.svg)](https://doi.org/10.5281/zenodo.25795465)
[![PBOM Standard (Concept DOI)](https://img.shields.io/badge/PBOM%20Standard-10.5281%2Fzenodo.25561538-teal)](https://doi.org/10.5281/zenodo.25561538)
[![PBOM v1.2.0 CI](https://img.shields.io/badge/PBOM-v1.2.0%20Draft%202020--12-blue)](schemas/pbom_schema_v1_2.json)
[![Checkers: 43/43 PASS](https://img.shields.io/badge/Seven%20Cones-43%2F43%20PASS%20(1%2C129%20Files)-brightgreen)](manifests/V12_GLN_6CONES_MULTI_CHECKER_CERT.json)
[![Lean v4.34.1 Certs: 14/14](https://img.shields.io/badge/Lean%20v4.34.1%20Certs-14%2F14%200%20sorry-brightgreen)](lean_certs/ToGLAndEpsilonWitnessCert.lean)
[![License: Apache-2.0 / CC-BY-4.0](https://img.shields.io/badge/License-Apache--2.0%20%2F%20CC--BY--4.0-green)](LICENSE)
[![Third-Party Lean: 0](https://img.shields.io/badge/Third--Party%20.lean%20Files-0%20Redistributed-brightgreen)](ATTRIBUTION.md)

> **Strict Three-Layer Attribution & Zero Third-Party Redistribution Notice:** This release kit distributes **zero** third-party `.lean` source files from `constantterm/gln`, `AndrewVSutherland/alpoge-anon-claude`, `lsernau/abc-lean`, or `Anuja-Khatri/consilience-gln-statement-map` (`0 B` mutated upstream). All classical mathematics (Layer 1) and upstream Lean 4 formal proofs / concurrent community audits (Layer 2) belong strictly to their respective authors. The two standalone `.lean` files under [`lean_certs/`](lean_certs/) (`ToGLAndEpsilonWitnessCert.lean` and `glmeas_section_scoping_probe.lean`) are original Layer 3 Apache-2.0 verification certificates authored for this audit.

---

## What Is New in `v1.2.0` (Preserving All `v1.0.0` and `v1.1.0` Measurements)

1. **Complete `6/6` Zero-RH-Overlap Compact Sub-Cones Certified (`1,129` Distinct Upstream Files, `43/43` Multi-Checker Passes):**
   - [`manifests/V12_GLN_6CONES_MULTI_CHECKER_CERT.json`](manifests/V12_GLN_6CONES_MULTI_CHECKER_CERT.json) records full from-scratch CPU builds (Lean `v4.34.1`, pinned Mathlib `d13f23b7`, `0 MiB` GPU VRAM) and `6`-checker replay (`lean v4.34.1`, `leanchecker --from-export`, `leanchecker-paranoid`, Rust `nanoda_bin`, `con-leche --verified`, `con-ron --verified`) across all `6/6` zero-RH-overlap compact sub-cones:
     - **Batch 1 (`4` pairwise-disjoint cones, PBOM `501255c1c2427bac`):** `HyperellipticCurve` (`9` files), `DualLieAlgebra` (`27` files), `PCurvature.GrothendieckKatz.Independence.Varieties` (`29` files), and `CoveringTowers.Exact.Example.Main` (`91` files) — `156` files, `20,520` LOC, `13` headline declarations, `24/24` PASS.
     - **Batch 2 (`2` pairwise-disjoint cones, PBOM `b80f58b638374bb1`):** `ProPReciprocityLaw.Descent.Examples` (`141` files) and `CoveringTowers.Main` (`267` files) — `408` files, `55,944` LOC, `10` headline declarations, `12/12` PASS.
     - **Transparent deduplication:** Deducting the sole two non-empty intersections (`78` shared between `CoveringTowers.Main` and `CoveringTowers.Exact.Example.Main` + `6` shared between `ProPReciprocityLaw.Descent.Examples` and `HyperellipticCurve` = `84` overlap files, `11,304` LOC) yields **`480` deduplicated unique zero-RH upstream files** (`65,160` LOC, `23` headline declarations, `36/36` PASS, `0` files overlapping the RH cone).
     - **Grand Total (`7` Certified Cones):** Combined with the `649`-file RH cone (`7/7` PASS, `74,580` LOC, `5` certified targets), our independently kernel-certified upstream footprint reaches **`1,129` distinct upstream `.lean` files (`0.87%`), `139,740` LOC, `28` certified target declarations, and `43/43` multi-checker passes** — all strictly under standard axioms `{propext, Classical.choice, Quot.sound}` only.

2. **Full Closure of All Four Tier-C `Classical.epsilon` Sites & Independent Audit of `frame_independence/` (`shtukas_all_frames`):**
   - Verified all `5` upstream solution-file witness anchors located by A. Khatri (`@Anuja-Khatri`; full three-layer attribution in [`ATTRIBUTION.md`](ATTRIBUTION.md)) directly in `constantterm/gln@9924a353b78b`: `Degree.lean:85,91`, `Existence.lean:110`, `CupProductLimit.lean:49`, `Frobenius.lean:171`, and `GaloisLevels.lean:354`.
   - [`manifests/FRAME_INDEPENDENCE_AUDIT.json`](manifests/FRAME_INDEPENDENCE_AUDIT.json) records our independent read-only audit of `Anuja-Khatri/consilience-gln-statement-map/tree/main/frame_independence` (commit `d7a33b66`, building on `@itzikgolo`'s `lang_iff_all_frames` route):
     - **Locally re-verified from scratch (Lean `v4.34.1`, `-j 2`, `0 MiB` GPU VRAM):** All `133/133` transitive `gln` dependency modules (`17,932` LOC) + `FrameAudit.lean` (`0` errors, `0` warnings, `0/12` static bypass vectors), live `#print axioms` = `[propext, Classical.choice, Quot.sound]` on `ZAt_frame`, `isPositive_iff_all_frames`, and `lang_iff_all_frames`, and live `leanchecker FrameAudit` exit `0`.
     - **Statically and upstream build-log audited (`FrameAuditHeadline.lean`, `5,609`-module closure):** Verified `0/12` static bypass hits, verbatim statement preservation against `Challenge.lean:37222-37223`, direct composition of our locally re-verified equivalences, and upstream `build.log` (`14534 jobs`, standard axioms only, `11,081`-constant compiled-term walk confirming all `5/5` uses of `GalRep.frame`).

3. **Adelic Lusin–Souslin Borel Closure, `Results.words` Guard Narrowing, `#236` `public import` Reachability, and `stmt-v5` Reconciliation:**
   - **Adelic Borel agreement (`SymplecticTransfer.glMeas`):** Records the Lusin–Souslin Polish-space closure (A. Khatri; Kechris Theorem 15.1) establishing `borel(GL_n(Ad F)) = Units.instMeasurableSpace` even where `Units.val` fails to be a topological embedding.
   - **Guard scope refinement (`Results.words`):** Records the exact narrowing (A. Khatri) that `10` of the `11` other directly guarded headlines carry unguarded conjuncts, leaving `Results.galois_to_automorphic` as the sole headline depending on `Results.words` as a whole.
   - **Chronological `55` count & `public import` reachability (`#236`):** Credits `@Impius-Lab` for first noting the raw `55` `Classical.epsilon` count and `"enable_nanoda": false`, while proving `Top8` (`Results.All`) transitively reaches `5,183/5,183` (`100.00%`) of `AbcConjecture/` (`154` cross-directory imports incl. Lean 4.34 `public import`, reaching `Effective.Main` in `15` hops) and `939/939` (`100.00%`) of `ZilberPink/` (`97` cross-directory imports).
   - **Statement-layer `v5` reconciliation (`#179`):** Records reconciliation with `@LostInIntrospection`'s `gln-2e2c0bfdd88e-stmt-v5` (`13,861` declarations, `434,232` edges from the `246,247,412`-edge Stage 2 graph, `inductive -> ctor` links directly bridging the `Prop`-valued `structure` barrier, and `3,858/3,858` `comparator.json` roots incorporating `@CYBELYSIA`'s `19` extra challenge seeds).

4. **Preserved `v1.0.0` + `v1.1.0` Verified Baseline:**
   - `129,497`-file DAG (`100.00%` reachability, `16,369,610` LOC, `1` comment-only line, `0/12` static bypass hits), three-way git-blob lineage (`9/9` Lake pins, `4` exact blobs), `5,231/5,231` LIFO/Unicode/`_root_.` parser (`521/521` `comparator.json` non-proof recall), `29/29` unified verbatim statement-faithfulness catalog (`14 + 11 + 3 + 1 = 29`), live `37,779`-line Lean `v4.34.1` kernel scan (`19,401` constants, `0` `Units.instMeasurableSpace` uses), and `14/14` zero-`sorry` formal Lean `v4.34.1` theorems (`ToGLAndEpsilonWitnessCert.lean`).

---

## One-Command Independent Verification

```bash
sha256sum -c SHA256SUMS && python3 scripts/verify_v1_2_paper_numbers.py --require-cert
```

## Citation

Please cite the **Zenodo Concept DOI** (`10.5281/zenodo.25795464`), which always resolves to the latest version (see [`CITATION.cff`](./CITATION.cff)):

```bibtex
@misc{aksoy2027glnaudit,
  author       = {Aksoy, Kas{\i}m Emre},
  title        = {Independent Audit of constantterm/gln (v1.2.0): Complete 29-Headline Statement-Faithfulness Closure, Frame-Independence Verification, and Multi-Checker Certification of Seven Minimal Cones (1,129 Distinct Files)},
  year         = {2027},
  month        = jan,
  publisher    = {Zenodo},
  version      = {1.2.0},
  doi          = {10.5281/zenodo.25795464},
  url          = {https://doi.org/10.5281/zenodo.25795464},
  note         = {Concept DOI (always resolves to latest release); Version 1.0.0 archival record: 10.5281/zenodo.25795465}
}
```

## Licensing & Attribution
- **Exposition (`paper/`):** `CC-BY-4.0`
- **Audit Scripts, Original Layer-3 Lean Certificates (`lean_certs/`), Manifests, Schemas, & CI:** `Apache-2.0`
- **Upstream Attribution:** Preserved verbatim in [`ATTRIBUTION.md`](ATTRIBUTION.md) and [`NOTICE`](NOTICE).
