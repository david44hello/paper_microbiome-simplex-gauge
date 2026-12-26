<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-25-000028](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000028&version=1).**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 25, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_microbiome-simplex-gauge/
<!-- LIVE-LINKS-END -->

# Relative Abundances and Monocultures Cannot Distinguish Globally Stable Competition from Mutualism

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_microbiome-simplex-gauge/

Theorem numbers as in version 3 of the paper.

Version 3 of the paper describes the earlier 51-statement release; this package adds `thm_3_1_singleton_example` and `thm_4_3_box_not_invariant`, bringing the comparison to 53 statements.

Lean 4 source: https://github.com/david44hello/paper_microbiome-simplex-gauge/tree/main/lean (53 compared statements checked with `lake comparator` using `nanoda` 0.4.32).

All 53 compared statements are proved from Lean's three standard axioms, with no custom axioms and no outside results assumed (the rounding result in Theorem 4.3 takes a supplied operator-error bound on `𝒢^⊥`, and the Rayleigh result in Theorem 4.4(1) takes a supplied whitening matrix `W` with `Wᵀ D_⊥ W = I` and contrast orthogonality; the comparison does not construct those inputs): Section 1.3 normalization and Frobenius-orthogonal projection (`setup_normalized`, `setup_projection`); Theorem 2.1 projective gauge bijection; Theorem 2.2 automatic admissibility under Volterra–Goh diagonal stability, global asymptotic stability for every solution staying in the open face, competition–mutualism twins, and convex LMI cone; Theorem 2.3 completeness converse and sign locks; Remark 2.4's two matrix examples and the Section 2.1 six-species rational check; Theorem 3.1 monoculture blindness, singular example, competitive sign-flip ray, non-flipping example, and the `I_adm(B) = {1}` singleton example (`thm_3_1_singleton_example`); Theorem 3.2 spike-in calibration rank/threshold criterion, sign ambiguity, and OLS bounds; Remark 3.3's algebraic sign identity; Corollary 3.4 maximum-volume bound, `c_0 ≤ 1/√n` ceiling, and bias-ratio collapse; Theorem 4.1 naive `OD₆₀₀ × 16S` inconsistency at a diagonal matrix and as a three-species polynomial obstruction; Theorem 4.2 bias invariance, held-out prediction, and sign preservation; Theorem 4.3 exact LP duality certificates (with the contrast-operator adjoint checked by `contrastAdjoint_spec`), Hölder rounding margin for rounded designs given a supplied operator-error bound on `𝒢^⊥`, cone characterization, and positive-scaling invariance of unboxed `𝒞_cmd` versus failure of any fixed box cap `M ≥ 1` under bias rescaling (`thm_4_3_box_not_invariant`); and Theorem 4.4(1) exact finite-sample Rayleigh bound (`thm_4_4_1_rayleigh`, taking contrast orthogonality and whitening identities as inputs).

Not formalized here: ODE solution existence, the Gaussian `F_{m,m}` tail bound of Theorem 4.4(2), density and full Lebesgue measure beyond the nonzero polynomial obstruction in Theorem 4.1, identifying growth signs from monoculture survival/extinction in Remark 3.3, Remark 2.4's explicit singleton-only kernel-dimension calculation, the nonuniform Figure 2(a) calculation, Remark 4.5's distributional and rank-deficiency/truncation remarks, and the empirical data analyses. See [WHAT_TO_READ.md](WHAT_TO_READ.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for exact scopes.

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 53 distinct declarations across 53 mapped rows (9 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

3. To run the standalone statement-and-kernel comparison, run `lake comparator --config=comparator.json` (which compares all 53 statements in [RegistryChallenge.lean](RegistryChallenge.lean) against [RegistrySolution.lean](RegistrySolution.lean)).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
