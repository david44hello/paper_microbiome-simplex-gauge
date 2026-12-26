# Relative Abundances and Monocultures Cannot Distinguish Globally Stable Competition from Mutualism

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-25)  
**Permanent record:** https://mathpreprints.org/UFXHE.VASTZ  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25629630  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25325408  
**Hexagon Math:** https://hexagonmath.org/2612.05124

## Abstract

In any n-species generalized Lotka–Volterra (gLV) system ẋᵢ = xᵢ(rᵢ + (Ax)ᵢ) (r ∈ ℝⁿ), the (n+1)-parameter map r̃ = Sᵣr, Ã = Sᵣ(αA − rcᵀ) preserves all interior relative abundances and invasion signs of equilibria x in the positive-denominator domain α + cᵀx > 0. When both normalized matrices B and B̃ are Volterra–Goh diagonally stable, two-sided admissibility is automatic and gives a bijection of the 2ⁿ-state Linear Complementarity Problem (LCP) graph. For every n ≥ 2, globally stable purely competitive and purely mutualistic systems share all 2ⁿ − 1 compositions, invasion signs, and monoculture carrying capacities Kᵢ. Given the contrast ray, unique recovery of the scaled interaction matrix requires m ≥ n + 1 full-rank spike-in communities (which suffices for all signs and is needed to guarantee sign recovery in the worst case), with σ_min(Q_M*) ≥ c₀/√(n+1). Naive OD₆₀₀ × 16S scaling fails pairwise gLV generically for n ≥ 3, while projective fitting raises human-gut certified LCP R² by +46.9 to +59.0 percentage points and rational Farkas duals certify incompatibility on protist and soil data.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_microbiome-simplex-gauge/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32). All 53 checked statements (Section 1.3 normalization and projection, Theorems 2.1–2.3, Remark 2.4's two matrix examples, Section 2.1 six-species check, Theorem 3.1 including its singleton example, Theorem 3.2 with its n-monoculture sign example, the algebraic sign identity of Remark 3.3, Corollary 3.4 under maximum-volume and conditioning hypotheses, Theorems 4.1–4.3 including fixed-box rescaling failure for every cap M ≥ 1 and with rounding taking a supplied operator-error bound, and part 1 of Theorem 4.4 taking contrast and whitening identities (contrast proved separately; neither the operator-error bound nor the whitening matrix is constructed inside the comparison), where stability in Theorem 2.2(1) and Theorem 3.1(2) holds for open-face solutions and Theorem 4.1 covers the diagonal case and a nonzero three-species polynomial obstruction under ratio and feasibility hypotheses) are proved using only Lean's three standard axioms, with no outside results assumed. Version 3 of the paper describes the earlier 51-statement release; `lean/` here adds `thm_3_1_singleton_example` and `thm_4_3_box_not_invariant`. Identifying growth signs from monoculture survival or extinction in Remark 3.3, Theorem 4.4(2)'s Gaussian tail bound, ODE solution existence, density and full-measure claims of Theorem 4.1, Remark 2.4's explicit singleton-only kernel-dimension remark, the nonuniform Figure 2(a) calculation, Remark 4.5's distributional and rank-deficiency/truncation remarks, and empirical analyses are not formalized as stated.

Theorem numbers as in version 4 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000028&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_microbiome-simplex-gauge/

## Contents

- `paper/microbiome_simplex_gauge_v4.pdf`: the paper (v4, 21 pages).
- `paper/microbiome_simplex_gauge_v4.tex`: its LaTeX source.
- `paper/figures/fig1_overview_gauge_threshold.pdf, paper/figures/fig2_monoculture_and_gut_twins.pdf, paper/figures/fig3_cross_kingdom_and_lcp.pdf, paper/figures/fig4_farkas_spectral_and_spikein.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_microbiome-simplex-gauge/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_microbiome-simplex-gauge/blob/main/timestamps/v2/SHA256SUMS.txt) (40 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 15:03:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980943** (`2026-12-20 15:16:41 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_microbiome-simplex-gauge/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_microbiome-simplex-gauge/blob/main/timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 15:12:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981319** (`2026-12-23 15:19:56 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_microbiome-simplex-gauge/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_microbiome-simplex-gauge/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 13:10:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981555** (`2026-12-25 13:26:39 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
