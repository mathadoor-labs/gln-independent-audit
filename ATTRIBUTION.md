# Attribution and Three-Layer Credit Notice

This repository contains **zero redistributed `.lean` source files** from any upstream project. All original extraction scripts, statement-faithfulness auditors, PBOM v1.2.0 manifests, verification certificates, and expository notes are strictly scoped to **Layer 3 (independent auditing, minimal-cone isolation, multi-checker certification, and exposition)** and claim **zero mathematical priority or formalization authorship** over Layers 1 and 2.

## Layer 1 — Original Classical Mathematics
All underlying mathematical conjectures and foundational theorems belong strictly to their historical authors:
- B. Riemann (1859), E. Hecke (1917), E. Landau (1905) — Riemann hypothesis and Hecke $L$-functions.
- R. P. Langlands (1970), G. Henniart (2000), L. Lafforgue (2002) — Langlands reciprocity and functoriality for $\mathrm{GL}_n$.
- A. Selberg (1965) — Selberg eigenvalue $1/4$ conjecture for congruence subgroups.
- P. Deligne (1974, 1980), J.-M. Fontaine & B. Mazur (1995) — Weil conjectures, purity, weight–monodromy, and geometric Galois representations.
- A. Grothendieck & N. M. Katz (1970, 1972) — Grothendieck section conjecture and Grothendieck–Katz $p$-curvature conjecture.

## Layer 2 — Upstream Formalizations & Independent Verification Baselines
- **`constantterm/gln`** (commit `9924a353b78b2920c20fdf585ae0e302d6206451`, December 29, 2026, `Apache-2.0`, Lean `v4.34.1`, Mathlib `d13f23b7`): Primary audited repository (`129,497` `.lean` files, `29` `Results.*` headline declarations).
- **`AndrewVSutherland/alpoge-anon-claude`** (commit `d4095ece07abc1a29b3b774a14932f72dc158b13`, December 16, 2026, `Apache-2.0`, Lean `v4.34.1`, Mathlib `d13f23b7`): Forensic cross-lineage baseline (`9/9` bit-identical `lake-manifest.json` pins and `4` bit-identical `.lean` git blobs).
- **`lsernau/abc-lean`** (commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, December 2026, `Apache-2.0`, Lean `v4.36.0`, Mathlib `fc4f59e5`): Apples-to-apples baseline for `Theorems.Riemann` (`542` files, `101,270` LOC).
- **The Mathlib Community (`leanprover-community/mathlib4`)** (`Apache-2.0`): Canonical Lean 4 formalizations of `_root_.RiemannHypothesis`, `DirichletCharacter`, `UpperHalfPlane`, `Laplacian`, `NumberField`, `Scheme`, and `PowerSeries`.

## Layer 3 — Independent Audit & Tooling Scope (This Package)
- **Author:** Kasım Emre Aksoy (Independent Researcher, Istanbul, Türkiye; ORCID `0009-0009-9200-5274`).
- **Scope:** Read-only repository anatomy, 3-stratum statement-faithfulness classification of all `29` `Results.*` targets in `Challenge.lean`, 3-way git-blob forensic cross-lineage comparison, minimal-cone isolation (`649/129,497` files) and local multi-checker certification closing `comparator.json`'s `enable_nanoda=false` gap, and PBOM v1.2.0 (`upstream_mathematical_lineage`) sealing.
- **Licensing:** Exposition and technical paper `CC-BY-4.0`; original Python scripts, PBOM v1.2.0 manifests, and CI workflows `Apache-2.0`.
