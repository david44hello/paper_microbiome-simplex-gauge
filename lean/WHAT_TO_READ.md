# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), the algebraic and linear-algebraic results of the paper on the projective gauge symmetry of steady-state generalized Lotka–Volterra (gLV) data (version 3 theorem numbering; version 3 of the paper describes the earlier 51-statement release, and this package adds `thm_3_1_singleton_example` and `thm_4_3_box_not_invariant`, bringing the comparison to 53 statements). The standalone challenge definitions and 53 theorem statements for `lake comparator` are in [RegistryChallenge.lean](RegistryChallenge.lean), matching [SimplexGauge/Defs/Basic.lean](SimplexGauge/Defs/Basic.lean) and [SimplexGauge/Paper/Statements.lean](SimplexGauge/Paper/Statements.lean). [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps the results considered here: the Lean theorem for each formalized claim, or what lies outside the formalization and why. Each summary below inherits every hypothesis of its Lean theorem; the Lean statements are the exact claims.

Every theorem below is proved unconditionally from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). No custom axiom, no cited external result, and no unproven step of the paper is assumed.

The comments above the compared theorems summarize their mathematical content and principal hypotheses; some hypotheses are inherited from the paper's setup or appear only in the Lean signatures. Other library comments, including file headers, are also short summaries and do not always repeat every hypothesis. What is proved is the Lean statement below the comment.

## Definitions

Species are indexed by `Fin n`. An equilibrium of the gLV system `ẋᵢ = xᵢ (rᵢ + (A x)ᵢ)` is a vector `x ≥ 0` with `rᵢ + (A x)ᵢ = 0` on its support; it is saturated when every absent species has invasion rate `r_l + (A x)_l ≤ 0` (the linear complementarity problem). The normalized matrix is `B_ij = −A_ij / r_i`. The gauge transformation is `r̃ = S_r r`, `Ã = S_r (α A − r cᵀ)`, with the map `Φ(x) = x / (α + cᵀx)`. The gauge subspace `𝒢` consists of the matrices with equal rows, `𝒢^⊥` of those with zero column sums, and `Π_{𝒢^⊥}(B) = (I − 𝟏𝟏ᵀ/n) B`. A matrix is Volterra–Goh diagonally stable when `D B + Bᵀ D` is positive definite for a positive diagonal `D`. The smallest singular value is `σ_min(Q) = inf ‖Qv‖₂ / ‖v‖₂` over nonzero `v`, and the smallest eigenvalue of a symmetric matrix is the Rayleigh infimum. Several definitions use Lean's totalized real division, matrix inversion, and real infima; their intended mathematical interpretations apply under the positivity, dimension, rank, and nonsingularity hypotheses in the corresponding statements.

## Proved (53 compared statements)

Section 1.3.

- `setup_normalized`, `setup_projection`: equilibria of `(r, A)` are those of `B` and `g_l / r_l = 1 − (Bx)_l` (for nonzero `r_i`); `Π_{𝒢^⊥}` is the orthogonal projection onto `𝒢^⊥`.

Section 2: the gauge group and stable twins.

- Theorem 2.1 (`thm_2_1_phi_bijective`, `thm_2_1_identity`, `thm_2_1_normalized`, `thm_2_1_equilibrium_map`, `thm_2_1_bijection_iff`), for arbitrary `r`, `α > 0`, `S_r ≻ 0`: `Φ` is a bijection of the positive-denominator domains with the printed inverse; the identity `r̃ + ÃΦ(x) = α/(α + cᵀx) S_r(r + Ax)`; `B̃ = αB + 𝟏cᵀ` when `r > 0`; equilibria in the domain keep their support and relative abundances and their invasion rates are rescaled by a positive factor; and `Φ` is an exact bijection of all equilibria and all saturated equilibria, over all supports, if and only if two-sided admissibility holds.
- Theorem 2.2 (`thm_2_2_1_positive`, `thm_2_2_1_admissible`, `thm_2_2_1_global_stability`, `thm_2_2_2_twins`, `thm_2_2_3_lmi_cone`): diagonal stability of `B̃` forces `α + cᵀx(S) > 0` on every positive equilibrium; for a diagonally stable matrix every positive equilibrium is globally asymptotically stable on its open face (`thm_2_2_1_global_stability`, with Goh's Lyapunov function: every solution that stays in the face converges to it, and solutions that start close stay close); when both matrices are diagonally stable and `α > 0`, two-sided admissibility and the bijection follow; for every `n ≥ 2` the competitive matrix `I + γ𝟏𝟏ᵀ` (`γ > 0`) and the mutualistic matrix `I − μ𝟏𝟏ᵀ` (`0 < μ < 1/n`) are both strictly diagonally stable, and their equilibria correspond under the gauge map with the same compositions, invasion signs and saturated states (absolute abundances differ); the diagonally stable gauge slice is an open convex cone.
- Theorem 2.3 (`thm_2_3_1_converse`, `thm_2_3_unique`, `thm_2_3_2a_sign`, `thm_2_3_2b_even`): when `B` lies outside `𝒢` and the contrast kernel is a line, another matrix outside `𝒢` realizes the same compositions exactly when it is `αB + 𝟏cᵀ` with `α ≠ 0` and positive biomasses; `α` is unique; one matching nonzero invasion sign, or two-matrix diagonal stability with an even-cardinality coexisting subset, forces `α > 0`.
- The two matrix examples in Remark 2.4 (`rem_2_4_rank_one`, `rem_2_4_odd_example`) and the six-species example of Section 2.1 (`sec2_rational_check_n6`).

Section 3: monoculture blindness and spike-in calibration.

- Theorem 3.1 (`thm_3_1_ray`, `thm_3_1_1_right`, `thm_3_1_1_two_sided`, `thm_3_1_singular_example`, `thm_3_1_2_competitive`, `thm_3_1_noflip_example`, `thm_3_1_singleton_example`): for `B` outside the equal-row subspace with positive diagonal, the ray `αB + (1 − α)𝟏kᵀ` keeps all monoculture carrying capacities, is injective in `α`, and on its admissible set preserves compositions and invasion signs and carries saturated equilibria bijectively to saturated equilibria; that set contains `[1, 1 + ε)` under nonsingular coexisting blocks and `(1 − ε, 1 + ε)` when the inverse-block solutions also have nonzero coordinates; the printed singular example has admissible set `[1, ∞)`; for `I + γ𝟏𝟏ᵀ` with unit growth rates every `α` in `(1 + γ, n(1 + γ)/(n − 1))` flips every off-diagonal interaction to mutualism (the diagonal stays fixed) with strict diagonal stability; the `2 × 2` example `[[1,2],[2,1]]` stays positive off-diagonal; and the `3 × 3` matrix with rows `(1, -3, 2)`, `(-1, 1, 0)`, `(0, -1, 1)` has positive diagonal, lies outside `𝒢`, and has singleton admissible set `I_adm(B) = {1}` (`thm_3_1_singleton_example`).
- Theorem 3.2 (`thm_3_2_spikein_measurement`, `thm_3_2_1_calibration`, `thm_3_2_1_rates`, `thm_3_2_2_rank`, `thm_3_2_2_sign_ambiguity`, `thm_3_2_2_comp_example`, `thm_3_2_3_worst_case`, `thm_3_2_3_gauss_markov`, `thm_3_2_3_entrywise`): the spike-in data obey `Q_ℳ θ = y_ℳ` with signs independent of the sequencing efficiencies; growth rates are unidentifiable from equilibria; `θ` is unique exactly when `rank Q_ℳ = n + 1`; an entry moved by the kernel takes both strict signs on the admissible fiber exactly when the fiber meets the hyperplane where it vanishes, which happens for every off-diagonal entry of `I + γ𝟏𝟏ᵀ` under the monoculture calibration; the least-squares error bounds.
- Remark 3.3 (`rem_3_3_obligate_sign`) and Corollary 3.4 (`cor_3_4_maxvol`, `cor_3_4_ceiling`, `cor_3_4_bias_collapse`): the maximum-volume bound, the ceiling `c₀ ≤ 1/√n`, and `σ_min → 0` for `B = I₃` and `W = diag(L, L, 1)` as `L → ∞`.

Section 4: bias invariance and incompatibility certificates.

- Theorem 4.1 (`thm_4_1_residual`, `thm_4_1_diagonal`, `thm_4_1_generic`): when the ratios `β_k / w_k` are not constant, no pairwise matrix fits the naive `OD₆₀₀ × 16S` data of `B_* = diag(w)`; on a three-species block whose principal blocks are nonsingular with positive solutions, a nonzero polynomial in the entries of `B` vanishes wherever a pairwise fit exists (the three-coordinate polynomial obstruction).
- Theorem 4.2 (`thm_4_2_1_invariance`, `thm_4_2_2_prediction`, `thm_4_2_3_signs`): the observed compositions satisfy the centered contrast equations for `Δ^(w) = Π_{𝒢^⊥}(B W⁻¹)` whatever the sequencing efficiencies and biomasses; under the printed invertibility and normalization hypotheses these equations recover a held-out composition exactly; and the positive column scaling `B W⁻¹` preserves every entry sign of `B`. (The centered contrast itself need not keep the signs of `B`.)
- Theorem 4.3 (`thm_4_3_certificate`, `thm_4_3_feasible`, `thm_4_3_strong_duality`, `thm_4_3_holder_margin`, `thm_4_3_cmd_independence`, `thm_4_3_box_not_invariant`, with `contrastAdjoint_spec` checking the adjoint used): exact dual certificates, feasibility witness for `n ≥ 2`, strong duality, the Hölder margin for rounded designs given a supplied operator-error bound on `𝒢^⊥`, the characterization of `𝒞_cmd`, and both positive-scaling invariance of unboxed `𝒞_cmd` under `Δ ↦ Δ W⁻¹` and failure of invariance under any fixed box cap `M ≥ 1` for every `n ≥ 2` (`thm_4_3_box_not_invariant`).
- Theorem 4.4(1) (`thm_4_4_1_rayleigh`): the exact finite-sample Rayleigh bound taking contrast orthogonality `dᵀ u*_a = 0` and any whitening `W` with `Wᵀ D_⊥ W = I` as inputs.

## Not formalized here

- The existence of solutions of the differential equations; the stability theorem is stated for every solution that stays in the open face.
- Theorem 4.4(2), the `F_{m,m}` tail bound under the Gaussian working model; its pointwise input is `thm_4_4_1_rayleigh`.
- The density and full Lebesgue measure statements of Theorem 4.1 beyond the nonzero polynomial obstruction.
- Identifying growth signs from monoculture survival or extinction in Remark 3.3, Remark 2.4's explicit singleton-only kernel-dimension calculation, and the nonuniform Figure 2(a) calculation.
- The distributional observations, descriptive Welch–Satterthwaite index, and rank-deficiency/truncation warnings in Remark 4.5, together with the empirical data analyses in Sections 5–6, fall outside the formalization.

## Where the Lean proof takes another route

- Theorem 2.3(2b): the printed proof uses determinants of the even-cardinality block; the Lean proof uses a trace inequality. The lemma `stable_scale` in [SimplexGauge/Proofs/Trace.lean](SimplexGauge/Proofs/Trace.lean) needs only a coexisting subset of size at least two. The compared theorem retains the printed even-cardinality condition; starting directly from the gauge representation, it does not require the full converse theorem's kernel hypotheses, and no sharpness statement is proved.

## How the release is checked

All checks run with Lean 4.35.0 and Mathlib 4.35.0 on this folder's Lean files.

- `bash scripts/check.sh` builds the library, verifies the SHA-256 hashes of `SimplexGauge/Defs/Basic.lean` and `RegistryChallenge.lean` against [FROZEN_STATEMENTS_SHA256SUMS](FROZEN_STATEMENTS_SHA256SUMS), scans for forbidden constructs, and confirms that all 53 mapped declarations match [AUDIT.md](AUDIT.md) with only `propext`, `Classical.choice`, and `Quot.sound`.
- `lake comparator --config=comparator.json` verifies that every one of the 53 statements in `RegistryChallenge.lean` is proved in `RegistrySolution.lean` with identical statement and definitions using only Lean's three standard axioms.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
