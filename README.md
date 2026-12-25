# Relative Abundances and Monocultures Cannot Distinguish Globally Stable Competition from Mutualism

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/UFXHE.VASTZ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25569689  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25325408  
**Hexagon:** https://hexagonmath.org/2612.05124  

## Summary

In any n-species generalized Lotka–Volterra (gLV) system ẋᵢ = xᵢ(rᵢ + (Ax)ᵢ) (r ∈ ℝⁿ), the (n+1)-parameter map r̃ = Sᵣr, Ã = Sᵣ(αA − rcᵀ) preserves all interior relative abundances and invasion signs of equilibria x in the positive-denominator domain α + cᵀx > 0. When both normalized matrices B and B̃ are Volterra–Goh diagonally stable, two-sided admissibility is automatic and gives a bijection of the 2ⁿ-state Linear Complementarity Problem (LCP) graph. For every n ≥ 2, globally stable purely competitive and purely mutualistic systems share all 2ⁿ − 1 compositions, invasion signs, and monoculture carrying capacities Kᵢ. Given the contrast ray, unique recovery of the scaled interaction matrix requires m ≥ n + 1 full-rank spike-in communities (which suffices for all signs and is needed to guarantee sign recovery in the worst case), with σ_min(Q_M*) ≥ c₀/√(n+1). Naive OD₆₀₀ × 16S scaling fails pairwise gLV generically for n ≥ 3, while projective fitting raises human-gut certified LCP R² by +46.9 to +59.0 percentage points and rational Farkas duals certify incompatibility on protist and soil data.

## Repository Contents

- `paper/microbiome_simplex_gauge_v3.pdf` — Frozen `v3` manuscript PDF (21 pages).
- `paper/microbiome_simplex_gauge_v3.tex` — Public LaTeX source for `v3`.
- `lean/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (registered at tag [`v3.01`](https://github.com/david44hello/paper_microbiome-simplex-gauge/tree/v3.01/lean), Apache License 2.0).
- Earlier releases: tags [`v1`](https://github.com/david44hello/paper_microbiome-simplex-gauge/tree/v1), [`v2`](https://github.com/david44hello/paper_microbiome-simplex-gauge/tree/v2), [`v3`](https://github.com/david44hello/paper_microbiome-simplex-gauge/tree/v3), [`v3.01`](https://github.com/david44hello/paper_microbiome-simplex-gauge/tree/v3.01).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_microbiome-simplex-gauge/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32). All 53 checked statements (Section 1.3 normalization and projection, Theorems 2.1–2.3, Remark 2.4's two matrix examples, Section 2.1 six-species check, Theorem 3.1 including its singleton example, Theorem 3.2 with its n-monoculture sign example, the algebraic sign identity of Remark 3.3, Corollary 3.4 under maximum-volume and conditioning hypotheses, Theorems 4.1–4.3 including fixed-box rescaling failure and with rounding taking an operator-error bound, and part 1 of Theorem 4.4 taking contrast and whitening identities (contrast proved separately), where stability in Theorem 2.2(1) and Theorem 3.1(2) holds for open-face solutions and Theorem 4.1 covers the diagonal case and a nonzero three-species polynomial obstruction under ratio and feasibility hypotheses) are proved unconditionally using only Lean's three standard axioms. Version 3 of the paper describes the earlier 51-statement release; `lean/` here adds `thm_3_1_singleton_example` and `thm_4_3_box_not_invariant`. Identifying growth signs from monoculture survival or extinction in Remark 3.3, Theorem 4.4(2)'s Gaussian tail bound, ODE solution existence, density and full-measure claims of Theorem 4.1, Remark 2.4's explicit singleton-only kernel-dimension remark, the nonuniform Figure 2(a) calculation, Remark 4.5's distributional and rank-deficiency/truncation remarks, and empirical analyses are not formalized as stated.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000028&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_microbiome-simplex-gauge/

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the standalone comparator check, run `(cd lean && lake comparator --config=comparator.json)`.

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (40 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 15:03:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980943** (`2026-12-20 15:16:41 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 15:12:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981319** (`2026-12-23 15:19:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
