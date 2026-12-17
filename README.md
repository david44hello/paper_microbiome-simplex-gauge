# Relative Abundances and Monocultures Cannot Distinguish Globally Stable Competition from Mutualism

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source with figures, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Relative Abundances and Monocultures Cannot Distinguish Globally Stable Competition from Mutualism*.

## Summary

In any `n`-species generalized Lotka–Volterra (gLV) system `ẋ_i = x_i(r_i + (Ax)_i)` (`r ∈ ℝ^n`), the `(n + 1)`-parameter map `r̃ = S_r r`, `Ã = S_r(αA − r cᵀ)` preserves all interior relative abundances and invasion signs of equilibria `x` in the positive-denominator domain `α + cᵀ x > 0`. When both normalized matrices `B` and `B̃` are Volterra–Goh diagonally stable, two-sided admissibility is automatic and gives a bijection of the `2^n`-state Linear Complementarity Problem (LCP) graph. For every `n ≥ 2`, globally stable purely competitive and purely mutualistic systems share all `2^n − 1` compositions, invasion signs, and monoculture carrying capacities `K_i`. Given the contrast ray, unique recovery of the scaled interaction matrix requires `m ≥ n + 1` full-rank spike-in communities (which suffices for all signs and is needed to guarantee sign recovery in the worst case), with `σ_min(Q M*) ≥ c_0 / √(n + 1)`. Naive `OD₆₀₀ × 16S` scaling fails pairwise gLV generically for `n ≥ 3`, while projective fitting raises human-gut certified LCP `R²` by `+46.9` to `+59.0` percentage points and rational Farkas duals certify incompatibility on protist and soil data.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/microbiome_simplex_gauge_v1.pdf` | Frozen `v1` manuscript PDF (21 pages) |
| `paper/microbiome_simplex_gauge.tex` | Public LaTeX source for `v1` |
| `paper/figures/` | Four vector figure PDFs |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`51` mapped declarations across `23` `.lean` files, `0` custom axioms, net `0` unproved cited inputs) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`51` mapped declarations, `0` custom axioms, net `0` unproved cited inputs; Gaussian tail bound of Theorem 4.4(2), ODE solution existence, density/full-measure form of Theorem 4.1, and empirical data analyses remain in paper):** We verify in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), checked with `lake comparator` using `nanoda 0.4.32`, Theorems 2.1, 2.2, and 2.3, Theorem 3.1, Theorem 3.2, Corollary 3.4, Theorems 4.1, 4.2, and 4.3, and Theorem 4.4(1), together with the two matrix examples of Remark 2.4 and the six-species example of Section 2.1. Global asymptotic stability in Theorems 2.2(1) and 3.1(2) is proved via Goh's Lyapunov function for every solution that stays in the open face for all future time; Theorem 4.1 is proved at `B = diag(w)` and as a nonzero polynomial obstruction on a three-species block. The Gaussian tail bound of Theorem 4.4(2), the existence of ODE solutions, the density and full-measure form of Theorem 4.1, and the empirical data analyses remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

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
