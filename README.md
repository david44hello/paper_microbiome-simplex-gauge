# Relative Abundances and Monocultures Cannot Distinguish Globally Stable Competition from Mutualism

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 20, 2026; wording update, mathematics and Lean source unchanged from `v1`)  
**Zenodo DOI:** [`v2`: 10.5281/zenodo.25454526](https://doi.org/10.5281/zenodo.25454526) · [`v1`: 10.5281/zenodo.25325409](https://doi.org/10.5281/zenodo.25325409) · [Latest version: 10.5281/zenodo.25325408](https://doi.org/10.5281/zenodo.25325408)

This repository contains the frozen manuscript (`v2`), public LaTeX source with figures, and Lean 4 formalization companion (`lean/` and `comparator/`, unchanged from `v1`) for *Relative Abundances and Monocultures Cannot Distinguish Globally Stable Competition from Mutualism*.

## Summary

In any `n`-species generalized Lotka–Volterra (gLV) system `ẋ_i = x_i(r_i + (Ax)_i)` (`r ∈ ℝ^n`), the `(n + 1)`-parameter map `r̃ = S_r r`, `Ã = S_r(αA − r cᵀ)` preserves all interior relative abundances and invasion signs of equilibria `x` in the positive-denominator domain `α + cᵀ x > 0`. When both normalized matrices `B` and `B̃` are Volterra–Goh diagonally stable, two-sided admissibility is automatic and gives a bijection of the `2^n`-state Linear Complementarity Problem (LCP) graph. For every `n ≥ 2`, globally stable purely competitive and purely mutualistic systems share all `2^n − 1` compositions, invasion signs, and monoculture carrying capacities `K_i`. Given the contrast ray, unique recovery of the scaled interaction matrix requires `m ≥ n + 1` full-rank spike-in communities (which suffices for all signs and is needed to guarantee sign recovery in the worst case), with `σ_min(Q M*) ≥ c_0 / √(n + 1)`. Naive `OD₆₀₀ × 16S` scaling fails pairwise gLV generically for `n ≥ 3`, while projective fitting raises human-gut certified LCP `R²` by `+46.9` to `+59.0` percentage points and rational Farkas duals certify incompatibility on protist and soil data.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/microbiome_simplex_gauge_v2.pdf` | Frozen `v2` manuscript PDF (21 pages; MD5 `d088436e6420740e9ee1f1b43b44f6eb`) |
| `paper/microbiome_simplex_gauge_v2.tex` | Public LaTeX source for `v2` (MD5 `e157b029a04971c9d2a21f478a3687da`) |
| `paper/figures/` | Four vector figure PDFs |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`51` mapped declarations across `23` `.lean` files, `0` custom axioms, net `0` unproved cited inputs; byte-identical to `v1`) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`; byte-identical to `v1`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

The main results are verified in Lean 4 using only Lean's three standard axioms, checked with `lake comparator` using `nanoda 0.4.32`. Specifically, Theorems 2.1, 2.2, and 2.3, Theorem 3.1, Theorem 3.2, Corollary 3.4, Theorems 4.1, 4.2, and 4.3, and Theorem 4.4(1), together with the two matrix examples of Remark 2.4 and the six-species example of Section 2.1, are proved in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) from Lean's three standard axioms alone (`51` mapped declarations across `23` `.lean` files, `0` custom axioms). Global asymptotic stability in Theorems 2.2(1) and 3.1(2) is proved via Goh's Lyapunov function for every solution that stays in the open face for all future time; Theorem 4.1 is proved at `B = diag(w)` and as a nonzero polynomial obstruction on a three-species block. Not formalized: the Gaussian tail bound of Theorem 4.4(2), the existence of solutions of the differential equations, and the density and full-measure form of Theorem 4.1; the empirical results are data analyses. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (40 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 15:03:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980943** (`2026-12-20 15:16:41 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
