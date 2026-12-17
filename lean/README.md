# Lean proofs: the projective gauge symmetry of steady-state Lotka–Volterra data

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_microbiome-simplex-gauge).

This folder proves in Lean 4, with Lean's mathematical library, the paper's algebraic and linear-algebraic results: the projective rank-one gauge transformation and its exact bijection of equilibria and saturated equilibria (Theorem 2.1); automatic admissibility under Volterra–Goh diagonal stability, the competition–mutualism twins and the convex gauge cone (Theorem 2.2); the completeness converse and the sign locks (Theorem 2.3); monoculture blindness (Theorem 3.1); the spike-in calibration threshold, sign ambiguity and least-squares bounds (Theorem 3.2); the maximum-volume bound and its limits (Corollary 3.4); the incompatibility of naive `OD₆₀₀ × 16S` data with pairwise models, at a diagonal matrix and as a three-coordinate polynomial obstruction (Theorem 4.1); bias invariance of the contrast kernel (Theorem 4.2); the linear-programming certificates (Theorem 4.3); the finite-sample Rayleigh bound (Theorem 4.4(1)); and the global asymptotic stability of the equilibria of diagonally stable systems, with Goh's Lyapunov function, for every solution that stays in the open face for all future time (the existence of solutions is not stated). They are proved from Lean's three standard axioms, with no other axiom and no assumed result. The Gaussian tail bound of Theorem 4.4(2) is not formalized here.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 51 distinct declarations across 51 mapped rows (9 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
