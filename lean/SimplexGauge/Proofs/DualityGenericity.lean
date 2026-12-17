-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SimplexGauge.Defs.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Theorem 4.1 (genericity) and Theorem 4.3 (strong duality)
-/

@[expose] public section

namespace SimplexGauge

open Matrix

/-! ## Theorem 4.1, genericity -/

section Generic

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- `y(S) = adj(B_SS) 𝟏`, extended by zero off `S`. -/
def gAdjSol (B : Matrix (Fin 3) (Fin 3) R) (S : Finset (Fin 3)) : Fin 3 → R :=
  fun i => if h : i ∈ S then
    (adjugate (B.submatrix (Subtype.val : S → Fin 3) Subtype.val) *ᵥ fun _ => (1 : R)) ⟨i, h⟩
  else 0

/-- `det B_SS`. -/
def gBlockDet (B : Matrix (Fin 3) (Fin 3) R) (S : Finset (Fin 3)) : R :=
  (B.submatrix (Subtype.val : S → Fin 3) Subtype.val).det

/-- One cleared-denominator row of the consistency system on `S`. -/
def gConsRow (w β : Fin 3 → R) (B : Matrix (Fin 3) (Fin 3) R) (S : Finset (Fin 3)) : Fin 4 → R :=
  ![w 0 * gAdjSol B S 0 * ∑ k, β k * gAdjSol B S k,
    w 1 * gAdjSol B S 1 * ∑ k, β k * gAdjSol B S k,
    w 2 * gAdjSol B S 2 * ∑ k, β k * gAdjSol B S k,
    (∑ k, w k * gAdjSol B S k) * gBlockDet B S]

/-- The `4 × 4` consistency matrix on the subsets `T 0, …, T 3`. -/
def gConsMat (w β : Fin 3 → R) (B : Matrix (Fin 3) (Fin 3) R) (T : Fin 4 → Finset (Fin 3)) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun r => gConsRow w β B (T r)

lemma gAdjSol_map (f : R →+* R') (B : Matrix (Fin 3) (Fin 3) R) (S : Finset (Fin 3)) (i : Fin 3) :
    f (gAdjSol B S i) = gAdjSol (B.map f) S i := by
  unfold gAdjSol
  split_ifs with h
  · rw [RingHom.map_mulVec]
    have h1 : (adjugate (B.submatrix (Subtype.val : S → Fin 3) Subtype.val)).map f =
        adjugate ((B.map f).submatrix (Subtype.val : S → Fin 3) Subtype.val) := by
      have := RingHom.map_adjugate f (B.submatrix (Subtype.val : S → Fin 3) Subtype.val)
      simpa [RingHom.mapMatrix_apply, Matrix.submatrix_map] using this
    rw [h1]
    congr 2
    funext x
    simp
  · simp

lemma gBlockDet_map (f : R →+* R') (B : Matrix (Fin 3) (Fin 3) R) (S : Finset (Fin 3)) :
    f (gBlockDet B S) = gBlockDet (B.map f) S := by
  unfold gBlockDet
  rw [RingHom.map_det]
  simp [RingHom.mapMatrix_apply, Matrix.submatrix_map]

lemma gConsMat_map (f : R →+* R') (w β : Fin 3 → R) (B : Matrix (Fin 3) (Fin 3) R)
    (T : Fin 4 → Finset (Fin 3)) :
    (gConsMat w β B T).map f = gConsMat (fun k => f (w k)) (fun k => f (β k)) (B.map f) T := by
  ext r c
  fin_cases c <;> simp [gConsMat, gConsRow, map_sum, gAdjSol_map, gBlockDet_map]

/-- The matrix of indeterminates `X_{ij}`. -/
noncomputable def gXmat : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3 × Fin 3) ℝ) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

/-- The consistency polynomial `P(B)`. -/
noncomputable def gPoly (w β : Fin 3 → ℝ) (T : Fin 4 → Finset (Fin 3)) :
    MvPolynomial (Fin 3 × Fin 3) ℝ :=
  (gConsMat (fun k => MvPolynomial.C (w k)) (fun k => MvPolynomial.C (β k)) gXmat T).det

lemma gPoly_eval (w β : Fin 3 → ℝ) (T : Fin 4 → Finset (Fin 3)) (B : Matrix (Fin 3) (Fin 3) ℝ) :
    MvPolynomial.eval (fun ij => B ij.1 ij.2) (gPoly w β T) = (gConsMat w β B T).det := by
  unfold gPoly
  rw [RingHom.map_det, RingHom.mapMatrix_apply, gConsMat_map]
  have hX : gXmat.map (MvPolynomial.eval fun ij : Fin 3 × Fin 3 => B ij.1 ij.2) = B := by
    ext i j
    simp [gXmat]
  rw [hX]
  simp

/-- `adj A = det A • A⁻¹` for invertible `A`. -/
lemma gAdj_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (h : IsUnit A.det) :
    adjugate A = A.det • A⁻¹ := by
  rw [inv_def, smul_smul, Ring.mul_inverse_cancel _ h, one_smul]

lemma gAdjSol_eq (B : Matrix (Fin 3) (Fin 3) ℝ) (S : Finset (Fin 3)) (h : IsUnit (block B S).det) :
    gAdjSol B S = (block B S).det • blockSolution B S := by
  funext i
  simp only [gAdjSol, blockSolution, Pi.smul_apply, smul_eq_mul]
  split_ifs with hi
  · have h2 : B.submatrix (Subtype.val : S → Fin 3) Subtype.val = block B S := rfl
    rw [h2, gAdj_eq _ h, Matrix.smul_mulVec]
    rfl
  · simp

/-- The un-cleared row `(w_j x_j OD, …, N_obs)`. -/
def gXRow (w β x : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![w 0 * x 0 * ∑ k, β k * x k, w 1 * x 1 * ∑ k, β k * x k, w 2 * x 2 * ∑ k, β k * x k,
    ∑ k, w k * x k]

lemma gConsRow_eq (w β : Fin 3 → ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) (S : Finset (Fin 3))
    (h : IsUnit (block B S).det) :
    gConsRow w β B S = fun c => (block B S).det ^ 2 * gXRow w β (blockSolution B S) c := by
  have hd : gBlockDet B S = (block B S).det := rfl
  rw [gConsRow, gAdjSol_eq B S h, hd]
  funext c
  fin_cases c <;> simp [gXRow, Fin.sum_univ_three] <;> ring

lemma gXRow_fit (w β x m : Fin 3 → ℝ) (hfit : ∑ j, m j * naiveAbundance w β x j = 1) :
    gXRow w β x ⬝ᵥ ![m 0, m 1, m 2, -1] = 0 := by
  simp only [naiveAbundance, obsComposition, composition, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_three] at hfit
  set N := w 0 * x 0 + w 1 * x 1 + w 2 * x 2 with hN
  have hN0 : N ≠ 0 := by
    intro h0
    rw [h0] at hfit
    simp at hfit
  simp only [gXRow, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [← hN]
  have key : (w 0 * x 0 * (β 0 * x 0 + β 1 * x 1 + β 2 * x 2) * m 0 +
      w 1 * x 1 * (β 0 * x 0 + β 1 * x 1 + β 2 * x 2) * m 1 +
      w 2 * x 2 * (β 0 * x 0 + β 1 * x 1 + β 2 * x 2) * m 2 + N * -1) =
      N * (m 0 * ((β 0 * x 0 + β 1 * x 1 + β 2 * x 2) * (N⁻¹ * (w 0 * x 0))) +
        m 1 * ((β 0 * x 0 + β 1 * x 1 + β 2 * x 2) * (N⁻¹ * (w 1 * x 1))) +
        m 2 * ((β 0 * x 0 + β 1 * x 1 + β 2 * x 2) * (N⁻¹ * (w 2 * x 2))) - 1) := by
    field_simp
    ring
  rw [key, hfit, sub_self, mul_zero]

/-- The four subsets `{i₀}, {i₀, i₀+1}, {i₀, i₀+2}, {0,1,2}`. -/
def gT (i0 : Fin 3) : Fin 4 → Finset (Fin 3) :=
  ![{i0}, {i0, i0 + 1}, {i0, i0 + 2}, Finset.univ]

lemma gT_mem (i0 : Fin 3) (r : Fin 4) : i0 ∈ gT i0 r := by
  fin_cases r <;> simp [gT]

lemma gPoly_vanish (w β : Fin 3 → ℝ) (i0 : Fin 3) (B : Matrix (Fin 3) (Fin 3) ℝ)
    (hB : ∀ S : Finset (Fin 3), S.Nonempty → IsUnit (block B S).det)
    (Bh : Matrix (Fin 3) (Fin 3) ℝ)
    (hfit : ∀ S : Finset (Fin 3), S.Nonempty → ∀ i ∈ S,
      (Bh *ᵥ naiveAbundance w β (blockSolution B S)) i = 1) :
    (gConsMat w β B (gT i0)).det = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  refine ⟨![Bh i0 0, Bh i0 1, Bh i0 2, -1], ?_, ?_⟩
  · intro h
    have := congrFun h 3
    simp at this
  · funext r
    have hne : (gT i0 r).Nonempty := ⟨i0, gT_mem i0 r⟩
    have hrow := gConsRow_eq w β B (gT i0 r) (hB _ hne)
    have hf := hfit (gT i0 r) hne i0 (gT_mem i0 r)
    have hx := gXRow_fit w β (blockSolution B (gT i0 r)) (Bh i0) (by simpa [mulVec, dotProduct] using hf)
    have : (gConsMat w β B (gT i0) *ᵥ ![Bh i0 0, Bh i0 1, Bh i0 2, -1]) r =
        (block B (gT i0 r)).det ^ 2 *
          (gXRow w β (blockSolution B (gT i0 r)) ⬝ᵥ ![Bh i0 0, Bh i0 1, Bh i0 2, -1]) := by
      simp only [mulVec, gConsMat, Matrix.of_apply, hrow, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [this, hx, mul_zero]
    rfl

lemma gBlock_diag (w : Fin 3 → ℝ) (S : Finset (Fin 3)) :
    block (diagonal w) S = diagonal (fun k : S => w k) :=
  submatrix_diagonal _ _ Subtype.val_injective

lemma gBlockSolution_diag (w : Fin 3 → ℝ) (hw : ∀ k, 0 < w k) (S : Finset (Fin 3)) :
    blockSolution (diagonal w) S = fun k => if k ∈ S then (w k)⁻¹ else 0 := by
  have hinv : (block (diagonal w) S)⁻¹ = diagonal (fun k : S => (w k)⁻¹) := by
    rw [gBlock_diag]
    apply inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    convert diagonal_one with k
    exact mul_inv_cancel₀ (hw k).ne'
  funext k
  simp only [blockSolution]
  split_ifs with h
  · rw [hinv, mulVec_diagonal]
    simp
  · rfl

lemma gDet_diag_unit (w : Fin 3 → ℝ) (hw : ∀ k, 0 < w k) (S : Finset (Fin 3)) :
    IsUnit (block (diagonal w) S).det := by
  rw [gBlock_diag, det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => (hw k).ne')

/-- The (column-reduced) consistency determinant at `B_* = diag(w)`. -/
def gE (a b c : ℝ) : ℝ :=
  3 * a * (a + b) * (a + c) + (a + b) * (a + c) * (a + b + c) - 2 * a * (a + c) * (a + b + c)
    - 2 * a * (a + b) * (a + b + c)

/-- `gE a b c > 0` when `a = min` and `(a,b,c)` is not constant (the residual formula of Theorem 4.1). -/
lemma gE_pos (a b c : ℝ) (ha : 0 < a) (hb : a ≤ b) (hc : a ≤ c) (hbc : a < b ∨ a < c) :
    0 < gE a b c := by
  have hu : 0 ≤ b - a := by linarith
  have hv : 0 ≤ c - a := by linarith
  have huv : 0 < (b - a) + (c - a) := by rcases hbc with h | h <;> linarith
  have e : gE a b c = (b - a) * (c - a) * ((b - a) + (c - a)) +
        6 * (b - a) * (c - a) * a + 2 * ((b - a) + (c - a)) * a ^ 2 := by unfold gE; ring
  rw [e]
  have h1 : 0 ≤ (b - a) * (c - a) * ((b - a) + (c - a)) := by positivity
  have h2 : 0 ≤ 6 * (b - a) * (c - a) * a := by positivity
  have h3 : 0 < 2 * ((b - a) + (c - a)) * a ^ 2 := by positivity
  linarith

lemma gDet0 (a b c : ℝ) :
    (!![a, 0, 0, 1; a + b, a + b, 0, 2; a + c, 0, a + c, 2; a + b + c, a + b + c, a + b + c, 3] :
      Matrix (Fin 4) (Fin 4) ℝ).det = gE a b c := by
  have e12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := by decide
  have e22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
  have e32 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
  simp [det_succ_row_zero, Fin.sum_univ_succ, gE, e12, e22, e32]
  ring

lemma gDet1 (a b c : ℝ) :
    (!![0, a, 0, 1; 0, a + b, a + b, 2; a + c, a + c, 0, 2; a + b + c, a + b + c, a + b + c, 3] :
      Matrix (Fin 4) (Fin 4) ℝ).det = gE a b c := by
  have e12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := by decide
  have e22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
  have e32 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
  simp [det_succ_row_zero, Fin.sum_univ_succ, gE, e12, e22, e32]
  ring

lemma gDet2 (a b c : ℝ) :
    (!![0, 0, a, 1; a + b, 0, a + b, 2; 0, a + c, a + c, 2; a + b + c, a + b + c, a + b + c, 3] :
      Matrix (Fin 4) (Fin 4) ℝ).det = gE a b c := by
  have e12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := by decide
  have e22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
  have e32 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
  simp [det_succ_row_zero, Fin.sum_univ_succ, gE, e12, e22, e32]
  ring

lemma gEval_ne (w β : Fin 3 → ℝ) (hw : ∀ k, 0 < w k) (hβ : ∀ k, 0 < β k) (i0 : Fin 3)
    (hmin : ∀ k, β i0 / w i0 ≤ β k / w k) (hstrict : ∃ m, β i0 / w i0 < β m / w m) :
    (gConsMat w β (diagonal w) (gT i0)).det ≠ 0 := by
  have hrows : gConsMat w β (diagonal w) (gT i0) = Matrix.of fun r c =>
      (block (diagonal w) (gT i0 r)).det ^ 2 *
        gXRow w β (fun k => if k ∈ gT i0 r then (w k)⁻¹ else 0) c := by
    ext r c
    simp only [gConsMat, Matrix.of_apply, gConsRow_eq w β _ _ (gDet_diag_unit w hw _),
      gBlockSolution_diag w hw]
  have hdm := det_mul_column (fun r => (block (diagonal w) (gT i0 r)).det ^ 2)
    (Matrix.of fun r c => gXRow w β (fun k => if k ∈ gT i0 r then (w k)⁻¹ else 0) c)
  simp only [Matrix.of_apply] at hdm
  rw [hrows, hdm]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ =>
    pow_ne_zero _ (gDet_diag_unit w hw _).ne_zero) ?_
  have hw0 := (hw 0).ne'
  have hw1 := (hw 1).ne'
  have hw2 := (hw 2).ne'
  have hp0 : 0 < β 0 / w 0 := div_pos (hβ 0) (hw 0)
  have hp1 : 0 < β 1 / w 1 := div_pos (hβ 1) (hw 1)
  have hp2 : 0 < β 2 / w 2 := div_pos (hβ 2) (hw 2)
  obtain ⟨m, hm⟩ := hstrict
  obtain rfl | rfl | rfl : i0 = 0 ∨ i0 = 1 ∨ i0 = 2 := by fin_cases i0 <;> simp
  · have hs : β 0 / w 0 < β 1 / w 1 ∨ β 0 / w 0 < β 2 / w 2 := by
      obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
      all_goals first
        | exact absurd hm (lt_irrefl _)
        | exact Or.inl hm
        | exact Or.inr hm
    refine ne_of_eq_of_ne ?_ (gE_pos _ _ _ hp0 (hmin 1) (hmin 2) hs).ne'
    rw [← gDet0]
    congr 1
    ext r c
    fin_cases r <;> fin_cases c <;> simp [gXRow, gT, Fin.sum_univ_three, hw0, hw1, hw2] <;>
      (try field_simp) <;> ring
  · have hs : β 1 / w 1 < β 2 / w 2 ∨ β 1 / w 1 < β 0 / w 0 := by
      obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
      all_goals first
        | exact absurd hm (lt_irrefl _)
        | exact Or.inl hm
        | exact Or.inr hm
    refine ne_of_eq_of_ne ?_ (gE_pos _ _ _ hp1 (hmin 2) (hmin 0) hs).ne'
    rw [← gDet1]
    congr 1
    ext r c
    fin_cases r <;> fin_cases c <;> simp [gXRow, gT, Fin.sum_univ_three, hw0, hw1, hw2] <;>
      (try field_simp) <;> ring
  · have hs : β 2 / w 2 < β 0 / w 0 ∨ β 2 / w 2 < β 1 / w 1 := by
      obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
      all_goals first
        | exact absurd hm (lt_irrefl _)
        | exact Or.inl hm
        | exact Or.inr hm
    refine ne_of_eq_of_ne ?_ (gE_pos _ _ _ hp2 (hmin 0) (hmin 1) hs).ne'
    rw [← gDet2]
    congr 1
    ext r c
    fin_cases r <;> fin_cases c <;> simp [gXRow, gT, Fin.sum_univ_three, hw0, hw1, hw2] <;>
      (try field_simp) <;> ring

end Generic

theorem thm_4_1_generic_proof (w β : Fin 3 → ℝ) (hw : ∀ k, 0 < w k) (hβ : ∀ k, 0 < β k)
    (hρ : ∃ k l, β k / w k ≠ β l / w l) :
    ∃ P : MvPolynomial (Fin 3 × Fin 3) ℝ, P ≠ 0 ∧
      ∀ B : Matrix (Fin 3) (Fin 3) ℝ,
        (∀ S : Finset (Fin 3), S.Nonempty →
          IsUnit (block B S).det ∧ ∀ i, 0 < ((block B S)⁻¹ *ᵥ fun _ => (1 : ℝ)) i) →
        (∃ Bh : Matrix (Fin 3) (Fin 3) ℝ, ∀ S : Finset (Fin 3), S.Nonempty → ∀ i ∈ S,
          (Bh *ᵥ naiveAbundance w β (blockSolution B S)) i = 1) →
        MvPolynomial.eval (fun ij => B ij.1 ij.2) P = 0 := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ (fun k => β k / w k)
    Finset.univ_nonempty
  have hstrict : ∃ m, β i0 / w i0 < β m / w m := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    obtain ⟨k, l, hkl⟩ := hρ
    apply hkl
    have hk := le_antisymm (hcon k) (hi0 k (Finset.mem_univ _))
    have hl := le_antisymm (hcon l) (hi0 l (Finset.mem_univ _))
    rw [hk, hl]
  refine ⟨gPoly w β (gT i0), ?_, ?_⟩
  · intro hP
    have h := gPoly_eval w β (gT i0) (diagonal w)
    rw [hP, map_zero] at h
    exact gEval_ne w β hw hβ i0 (fun k => hi0 k (Finset.mem_univ _)) hstrict h.symm
  · intro B hB ⟨Bh, hfit⟩
    rw [gPoly_eval]
    exact gPoly_vanish w β i0 B (fun S hS => (hB S hS).1) Bh hfit

/-! ## Theorem 4.3, strong duality: finitely generated cones and LP duality -/

section LPDuality

/-- Finitely generated cones in a finite-dimensional real normed space are closed. -/
lemma lpIsClosedCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {I : Type*} (v : I → E) (s : Finset I) :
    IsClosed {x | ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i ∈ s, a i • v i = x} := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
  by_cases hli : LinearIndependent ℝ (fun i : s => v i)
  · set f : (s → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ (fun i : s => v i) with hfdef
    have hf : LinearMap.ker f = ⊥ :=
      LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hli)
    have horth : IsClosed {a : s → ℝ | ∀ i, 0 ≤ a i} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have hcl := (LinearMap.isClosedEmbedding_of_injective hf).isClosedMap _ horth
    convert hcl using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨fun i => a i, fun i => ha i, ?_⟩
      rw [hfdef, Fintype.linearCombination_apply]
      exact Finset.sum_coe_sort s (fun i => a i • v i)
    · rintro ⟨a, ha, rfl⟩
      refine ⟨fun i => if h : i ∈ s then a ⟨i, h⟩ else 0, fun i => ?_, ?_⟩
      · dsimp only
        split_ifs
        exacts [ha _, le_rfl]
      · rw [hfdef, Fintype.linearCombination_apply, ← Finset.sum_coe_sort s]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [i.2]
  · obtain ⟨g, hg, i1, hi1⟩ := Fintype.not_linearIndependent_iff.mp hli
    obtain ⟨g', hg', i2, hi2⟩ : ∃ g' : s → ℝ, ∑ i, g' i • v i = 0 ∧ ∃ i, 0 < g' i := by
      rcases lt_or_gt_of_ne hi1 with h | h
      · refine ⟨-g, ?_, i1, by simpa using h⟩
        simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hg, neg_zero]
      · exact ⟨g, hg, i1, h⟩
    set G : I → ℝ := fun i => if h : i ∈ s then g' ⟨i, h⟩ else 0 with hGdef
    have hG : ∑ i ∈ s, G i • v i = 0 := by
      rw [← hg', ← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [G, i.2]
    have hGs : ∀ i, i ∉ s → G i = 0 := fun i hi => by simp [G, hi]
    have heq : {x | ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i ∈ s, a i • v i = x} =
        ⋃ j ∈ s, {x | ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i ∈ s.erase j, a i • v i = x} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨a, ha, rfl⟩
        have hne : (s.filter fun i => 0 < G i).Nonempty := ⟨i2, by simp [G, hi2, i2.2]⟩
        obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image _ (fun i => a i / G i) hne
        rw [Finset.mem_filter] at hj
        set τ := a j / G j with hτ
        have hτ0 : 0 ≤ τ := div_nonneg (ha j) hj.2.le
        refine ⟨j, hj.1, fun i => a i - τ * G i, fun i => ?_, ?_⟩
        · by_cases hpos : 0 < G i
          · have hi : i ∈ s := by
              by_contra h
              rw [hGs i h] at hpos
              exact lt_irrefl _ hpos
            have := (le_div_iff₀ hpos).mp (hjmin i (Finset.mem_filter.mpr ⟨hi, hpos⟩))
            show 0 ≤ a i - τ * G i
            linarith
          · have hle : G i ≤ 0 := le_of_not_gt hpos
            show 0 ≤ a i - τ * G i
            nlinarith [ha i]
        · show ∑ i ∈ s.erase j, (a i - τ * G i) • v i = _
          have hjz : a j - τ * G j = 0 := by
            rw [hτ, div_mul_cancel₀ _ hj.2.ne']
            ring
          rw [Finset.sum_erase_eq_sub hj.1, hjz, zero_smul, sub_zero]
          simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hG, smul_zero,
            sub_zero]
      · rintro ⟨j, hj, a, ha, rfl⟩
        refine ⟨Function.update a j 0, fun i => ?_, ?_⟩
        · by_cases h : i = j
          · subst h
            simp
          · simp [Function.update_of_ne h, ha i]
        · rw [← Finset.add_sum_erase s _ hj]
          simp only [Function.update_self, zero_smul, zero_add]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [heq]
    exact Set.Finite.isClosed_biUnion s.finite_toSet fun j hj => ih _ (Finset.erase_ssubset hj)

/-- LP duality (inequality form): if `A x ≥ b` is feasible and `yᵀ A = cᵀ, y ≥ 0` is feasible, then
there are feasible `x, y` with `cᵀ x ≤ bᵀ y`. -/
lemma lpDuality {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (c : ι → ℝ)
    (hP : ∃ x, ∀ k, b k ≤ (A *ᵥ x) k) (hD : ∃ y, (∀ k, 0 ≤ y k) ∧ ∀ j, (y ᵥ* A) j = c j) :
    ∃ x y, (∀ k, b k ≤ (A *ᵥ x) k) ∧ (∀ k, 0 ≤ y k) ∧ (∀ j, (y ᵥ* A) j = c j) ∧
      c ⬝ᵥ x ≤ b ⬝ᵥ y := by
  classical
  obtain ⟨x0, hx0⟩ := hP
  obtain ⟨y0, hy0, hy0c⟩ := hD
  let vec : (κ → ℝ) → (ι → ℝ) → ℝ → (κ ⊕ ι ⊕ Unit → ℝ) :=
    fun u w θ => Sum.elim u (Sum.elim w fun _ => θ)
  let gen : ι ⊕ ι ⊕ κ ⊕ κ ⊕ Unit → (κ ⊕ ι ⊕ Unit → ℝ) :=
    Sum.elim (fun j => vec (fun k => A k j) 0 (-c j))
      (Sum.elim (fun j => vec (fun k => -A k j) 0 (c j))
        (Sum.elim (fun k => vec (fun k' => if k' = k then -1 else 0) 0 0)
          (Sum.elim (fun k => vec 0 (fun j => A k j) (b k)) (fun _ => vec 0 0 (-1)))))
  let K := {z | ∃ a : ι ⊕ ι ⊕ κ ⊕ κ ⊕ Unit → ℝ, (∀ i, 0 ≤ a i) ∧
    ∑ i ∈ Finset.univ, a i • gen i = z}
  have hK : IsClosed K := lpIsClosedCone gen Finset.univ
  by_cases hz : vec b c 0 ∈ K
  · obtain ⟨a, ha, hsum⟩ := hz
    have ev : ∀ e, ∑ i, a i * gen i e = vec b c 0 e := fun e => by
      rw [← hsum, Finset.sum_apply]
      simp [smul_eq_mul]
    refine ⟨fun j => a (Sum.inl j) - a (Sum.inr (Sum.inl j)),
      fun k => a (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))), fun k => ?_,
      fun k => ha _, fun j => ?_, ?_⟩
    · have h1 := ev (Sum.inl k)
      simp [gen, vec, Fintype.sum_sum_type] at h1
      have h2 := ha (Sum.inr (Sum.inr (Sum.inl k)))
      simp only [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      simp only [mul_comm (A k _)] 
      linarith
    · have h1 := ev (Sum.inr (Sum.inl j))
      simp [gen, vec, Fintype.sum_sum_type] at h1
      simp only [vecMul, dotProduct]
      linarith
    · have h1 := ev (Sum.inr (Sum.inr ()))
      simp [gen, vec, Fintype.sum_sum_type] at h1
      have h2 := ha (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
      simp only [mul_comm (c _), mul_comm (b _)]
      linarith
  · have hconv : Convex ℝ K := by
      rintro _ ⟨a1, ha1, rfl⟩ _ ⟨a2, ha2, rfl⟩ t1 t2 ht1 ht2 -
      refine ⟨fun i => t1 * a1 i + t2 * a2 i,
        fun i => add_nonneg (mul_nonneg ht1 (ha1 i)) (mul_nonneg ht2 (ha2 i)), ?_⟩
      simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    have hsmul : ∀ t : ℝ, 0 ≤ t → ∀ z ∈ K, t • z ∈ K := by
      rintro t ht _ ⟨a, ha, rfl⟩
      exact ⟨fun i => t * a i, fun i => mul_nonneg ht (ha i), by simp [mul_smul, Finset.smul_sum]⟩
    obtain ⟨f, u, hfu, hfK⟩ := geometric_hahn_banach_point_closed hconv hK hz
    have hu0 : u < 0 := by simpa using hfK 0 ⟨0, fun _ => le_rfl, by simp⟩
    have hfnn : ∀ z ∈ K, 0 ≤ f z := by
      intro z hzK
      by_contra hneg
      push Not at hneg
      have := hfK _ (hsmul _ (div_nonneg_of_nonpos hu0.le hneg.le) z hzK)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at this
      exact lt_irrefl _ this
    have hgen : ∀ i, 0 ≤ f (gen i) := fun i => hfnn _ ⟨fun i' => if i' = i then 1 else 0,
      fun i' => by dsimp only; split_ifs <;> norm_num, by simp [ite_smul]⟩
    set φ : κ ⊕ ι ⊕ Unit → ℝ := fun e => f (fun j => if e = j then 1 else 0) with hφ
    have hfrep : ∀ z, f z = ∑ e, z e * φ e := fun z => by
      have := LinearMap.pi_apply_eq_sum_univ (f : (κ ⊕ ι ⊕ Unit → ℝ) →ₗ[ℝ] ℝ) z
      simpa [φ, smul_eq_mul] using this
    have g1 : ∀ j, ∑ k, A k j * φ (Sum.inl k) = c j * φ (Sum.inr (Sum.inr ())) := by
      intro j
      have h1 := hgen (Sum.inl j)
      have h2 := hgen (Sum.inr (Sum.inl j))
      rw [hfrep] at h1 h2
      simp [gen, vec, Fintype.sum_sum_type] at h1 h2
      linarith
    have g3 : ∀ k, φ (Sum.inl k) ≤ 0 := by
      intro k
      have h1 := hgen (Sum.inr (Sum.inr (Sum.inl k)))
      rw [hfrep] at h1
      simp [gen, vec, Fintype.sum_sum_type] at h1
      linarith
    have g4 : ∀ k, -(b k * φ (Sum.inr (Sum.inr ()))) ≤ ∑ j, A k j * φ (Sum.inr (Sum.inl j)) := by
      intro k
      have h1 := hgen (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
      rw [hfrep] at h1
      simp [gen, vec, Fintype.sum_sum_type] at h1
      linarith
    have g5 : φ (Sum.inr (Sum.inr ())) ≤ 0 := by
      have h1 := hgen (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      rw [hfrep] at h1
      simp [gen, vec, Fintype.sum_sum_type] at h1
      linarith
    have gz : ∑ k, b k * φ (Sum.inl k) + ∑ j, c j * φ (Sum.inr (Sum.inl j)) < 0 := by
      have h1 := hfu
      rw [hfrep] at h1
      simp [vec, Fintype.sum_sum_type] at h1
      linarith
    set θ := φ (Sum.inr (Sum.inr ()))
    set uu : κ → ℝ := fun k => φ (Sum.inl k)
    set ww : ι → ℝ := fun j => φ (Sum.inr (Sum.inl j))
    set X := ∑ j, c j * ww j
    set Y := ∑ k, b k * uu k
    have S1 : ∑ k, uu k * ∑ j, A k j * ww j = θ * X := by
      simp only [Finset.mul_sum, X]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := g1 j
      calc ∑ k, uu k * (A k j * ww j) = (∑ k, A k j * uu k) * ww j := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = θ * (c j * ww j) := by rw [this]; ring
    have S2 : ∑ k, uu k * ∑ j, A k j * ww j ≤ -θ * Y := by
      have e : -θ * Y = ∑ k, -θ * (b k * uu k) := Finset.mul_sum _ _ _
      rw [e]
      refine Finset.sum_le_sum fun k _ => ?_
      have := mul_le_mul_of_nonpos_left (g4 k) (g3 k)
      calc uu k * ∑ j, A k j * ww j ≤ φ (Sum.inl k) * -(b k * θ) := this
        _ = -θ * (b k * uu k) := by ring
    have S3 : ∑ k, (∑ j, A k j * x0 j) * uu k ≤ Y := by
      refine Finset.sum_le_sum fun k _ => ?_
      have := hx0 k
      simp only [mulVec, dotProduct] at this
      exact mul_le_mul_of_nonpos_right this (g3 k)
    have S4 : ∑ k, (∑ j, A k j * x0 j) * uu k = θ * ∑ j, c j * x0 j := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := g1 j
      calc ∑ k, A k j * x0 j * uu k = (∑ k, A k j * uu k) * x0 j := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = θ * (c j * x0 j) := by rw [this]; ring
    have S5 : X = ∑ k, y0 k * ∑ j, A k j * ww j := by
      simp only [X, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := hy0c j
      simp only [vecMul, dotProduct] at this
      rw [← this, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    have S6 : -θ * ∑ k, y0 k * b k ≤ ∑ k, y0 k * ∑ j, A k j * ww j := by
      have e : -θ * ∑ k, y0 k * b k = ∑ k, -θ * (y0 k * b k) := Finset.mul_sum _ _ _
      rw [e]
      refine Finset.sum_le_sum fun k _ => ?_
      have := mul_le_mul_of_nonneg_left (g4 k) (hy0 k)
      calc -θ * (y0 k * b k) = y0 k * -(b k * θ) := by ring
        _ ≤ _ := this
    exfalso
    rcases lt_or_eq_of_le g5 with hθ | hθ
    · have h7 : θ * (X + Y) ≤ 0 := by nlinarith
      nlinarith
    · rw [hθ] at S4 S6
      simp at S4 S6
      linarith

end LPDuality

/-! ## Theorem 4.3: encoding (4.4)–(4.5) as an inequality-form LP -/

section StrongDuality

variable {n : ℕ}

/-- Pair index `(S, i)`. -/
abbrev SDQ (n : ℕ) := Finset (Fin n) × Fin n

/-- Constraint index: column sums `≥ 0`, `≤ 0`, diagonal `≥ 1`, `t ≥ 0`, `tσ ∓ ℒΔ ≥ 0`. -/
abbrev SDK (n : ℕ) := Fin n ⊕ Fin n ⊕ Fin n ⊕ Unit ⊕ SDQ n ⊕ SDQ n

/-- Variable index: the entries of `Δ` and `t`. -/
abbrev SDI (n : ℕ) := (Fin n × Fin n) ⊕ Unit

/-- Indicator of the constrained pairs (`S ∈ ℱ`, `|S| ≥ 2`, `i ∈ S`). -/
noncomputable def sdChi (F : Finset (Finset (Fin n))) (q : SDQ n) : ℝ :=
  if q.1 ∈ F ∧ 2 ≤ q.1.card ∧ q.2 ∈ q.1 then 1 else 0

/-- The coefficient of `Δ_ab` in `(ℒΔ)_{S,i}`. -/
noncomputable def sdCoef (p : Finset (Fin n) → Fin n → ℝ) (q : SDQ n) (ab : Fin n × Fin n) : ℝ :=
  ((if ab.1 = q.2 then 1 else 0) - (if ab.1 ∈ q.1 then (q.1.card : ℝ)⁻¹ else 0)) * p q.1 ab.2

lemma sdChi_nonneg (F : Finset (Finset (Fin n))) (q : SDQ n) : 0 ≤ sdChi F q := by
  unfold sdChi
  split_ifs <;> norm_num

lemma sd_contrast_expand (S : Finset (Fin n)) (p : Finset (Fin n) → Fin n → ℝ)
    (Δ : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    contrastEntry S (p S) Δ i = ∑ ab : Fin n × Fin n, sdCoef p (S, i) ab * Δ ab.1 ab.2 := by
  rw [Fintype.sum_prod_type]
  have h1 : (Δ *ᵥ p S) i = ∑ a, (if a = i then (1 : ℝ) else 0) * (Δ *ᵥ p S) a := by simp
  have h2 : (S.card : ℝ)⁻¹ * ∑ k ∈ S, (Δ *ᵥ p S) k =
      ∑ a, (if a ∈ S then (S.card : ℝ)⁻¹ else 0) * (Δ *ᵥ p S) a := by
    rw [Finset.mul_sum]
    simp [ite_mul, Finset.sum_ite_mem]
  rw [contrastEntry, h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← sub_mul]
  simp only [mulVec, dotProduct]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [sdCoef]
  ring

lemma sd_sum_chi (F : Finset (Finset (Fin n))) (f : SDQ n → ℝ) :
    ∑ q, sdChi F q * f q = ∑ S ∈ F.filter (fun S => 2 ≤ S.card), ∑ i ∈ S, f (S, i) := by
  rw [Fintype.sum_prod_type]
  have hin : ∀ S : Finset (Fin n), ∑ i, sdChi F (S, i) * f (S, i) =
      if S ∈ F ∧ 2 ≤ S.card then ∑ i ∈ S, f (S, i) else 0 := by
    intro S
    by_cases hA : S ∈ F
    · by_cases hB : 2 ≤ S.card
      · simp [sdChi, hA, hB, ite_mul, Finset.sum_ite_mem]
      · simp [sdChi, hA, hB]
    · simp [sdChi, hA]
  simp only [hin]
  rw [← Finset.sum_filter]
  congr 1
  ext S
  simp

lemma sd_adj_eq (F : Finset (Finset (Fin n))) (p : Finset (Fin n) → Fin n → ℝ)
    (lam : Finset (Fin n) → Fin n → ℝ) (a b : Fin n) :
    contrastAdjoint F p lam a b = ∑ q, sdChi F q * (lam q.1 q.2 * sdCoef p q (a, b)) := by
  rw [sd_sum_chi]
  simp only [contrastAdjoint, Matrix.of_apply, sdCoef]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The constraint rows. -/
noncomputable def sdRow (F : Finset (Finset (Fin n))) (p σ : Finset (Fin n) → Fin n → ℝ) :
    SDK n → SDI n → ℝ :=
  Sum.elim (fun b' => Sum.elim (fun ab => if ab.2 = b' then 1 else 0) (fun _ => 0))
  (Sum.elim (fun b' => Sum.elim (fun ab => if ab.2 = b' then -1 else 0) (fun _ => 0))
  (Sum.elim (fun a' => Sum.elim (fun ab => if ab = (a', a') then 1 else 0) (fun _ => 0))
  (Sum.elim (fun _ => Sum.elim (fun _ => 0) (fun _ => 1))
  (Sum.elim (fun q => Sum.elim (fun ab => -(sdChi F q * sdCoef p q ab))
      (fun _ => sdChi F q * σ q.1 q.2))
    (fun q => Sum.elim (fun ab => sdChi F q * sdCoef p q ab) (fun _ => sdChi F q * σ q.1 q.2))))))

noncomputable def sdA (F : Finset (Finset (Fin n))) (p σ : Finset (Fin n) → Fin n → ℝ) :
    Matrix (SDK n) (SDI n) ℝ :=
  Matrix.of (sdRow F p σ)

def sdB (n : ℕ) : SDK n → ℝ :=
  Sum.elim 0 (Sum.elim 0 (Sum.elim (fun _ => 1) 0))

def sdC (n : ℕ) : SDI n → ℝ :=
  Sum.elim 0 (fun _ => 1)

def sdX (Δ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : SDI n → ℝ :=
  Sum.elim (fun ab => Δ ab.1 ab.2) (fun _ => t)

section rows
variable (F : Finset (Finset (Fin n))) (p σ : Finset (Fin n) → Fin n → ℝ)
  (Δ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)

lemma sd_row1 (b' : Fin n) : (sdA F p σ *ᵥ sdX Δ t) (Sum.inl b') = ∑ a, Δ a b' := by
  simp [sdA, sdRow, sdX, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]

lemma sd_row2 (b' : Fin n) :
    (sdA F p σ *ᵥ sdX Δ t) (Sum.inr (Sum.inl b')) = -∑ a, Δ a b' := by
  simp [sdA, sdRow, sdX, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]

lemma sd_row3 (a' : Fin n) :
    (sdA F p σ *ᵥ sdX Δ t) (Sum.inr (Sum.inr (Sum.inl a'))) = Δ a' a' := by
  simp [sdA, sdRow, sdX, mulVec, dotProduct, Fintype.sum_sum_type]

lemma sd_row4 (u : Unit) :
    (sdA F p σ *ᵥ sdX Δ t) (Sum.inr (Sum.inr (Sum.inr (Sum.inl u)))) = t := by
  simp [sdA, sdRow, sdX, mulVec, dotProduct, Fintype.sum_sum_type]

lemma sd_row5 (q : SDQ n) :
    (sdA F p σ *ᵥ sdX Δ t) (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))) =
      sdChi F q * (σ q.1 q.2 * t - contrastEntry q.1 (p q.1) Δ q.2) := by
  rw [sd_contrast_expand, mul_sub, Finset.mul_sum]
  simp only [sdA, sdRow, sdX, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
  simp only [neg_mul, Finset.sum_neg_distrib, mul_assoc]
  ring

lemma sd_row6 (q : SDQ n) :
    (sdA F p σ *ᵥ sdX Δ t) (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))) =
      sdChi F q * (σ q.1 q.2 * t + contrastEntry q.1 (p q.1) Δ q.2) := by
  rw [sd_contrast_expand, mul_add, Finset.mul_sum]
  simp only [sdA, sdRow, sdX, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
  simp only [mul_assoc]
  ring

lemma sd_primal_of (h : PrimalFeasible F p σ Δ t) :
    ∀ k, sdB n k ≤ (sdA F p σ *ᵥ sdX Δ t) k := by
  obtain ⟨hperp, hdiag, ht, hb⟩ := h
  rintro (b' | b' | a' | u | q | q)
  · rw [sd_row1, hperp b']
    simp [sdB]
  · rw [sd_row2, hperp b']
    simp [sdB]
  · rw [sd_row3]
    simpa [sdB] using hdiag a'
  · rw [sd_row4]
    simpa [sdB] using ht
  · rw [sd_row5]
    simp only [sdB, Sum.elim_inr, Pi.zero_apply]
    unfold sdChi
    split_ifs with hq
    · have := abs_le.mp (hb q.1 hq.1 hq.2.1 q.2 hq.2.2)
      nlinarith [this.2]
    · simp
  · rw [sd_row6]
    simp only [sdB, Sum.elim_inr, Pi.zero_apply]
    unfold sdChi
    split_ifs with hq
    · have := abs_le.mp (hb q.1 hq.1 hq.2.1 q.2 hq.2.2)
      nlinarith [this.1]
    · simp

lemma sd_of_primal (h : ∀ k, sdB n k ≤ (sdA F p σ *ᵥ sdX Δ t) k) : PrimalFeasible F p σ Δ t := by
  refine ⟨fun b' => ?_, fun a' => ?_, ?_, fun S hS hc i hi => ?_⟩
  · have h1 := h (Sum.inl b')
    have h2 := h (Sum.inr (Sum.inl b'))
    rw [sd_row1] at h1
    rw [sd_row2] at h2
    simp [sdB] at h1 h2
    linarith
  · have h1 := h (Sum.inr (Sum.inr (Sum.inl a')))
    rw [sd_row3] at h1
    simpa [sdB] using h1
  · have h1 := h (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
    rw [sd_row4] at h1
    simpa [sdB] using h1
  · have h1 := h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (S, i))))))
    have h2 := h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (S, i))))))
    rw [sd_row5] at h1
    rw [sd_row6] at h2
    have hchi : sdChi F (S, i) = 1 := by simp [sdChi, hS, hc, hi]
    rw [hchi] at h1 h2
    simp [sdB] at h1 h2
    rw [abs_le]
    constructor <;> linarith

end rows

lemma sd_col1 (F : Finset (Finset (Fin n))) (p σ : Finset (Fin n) → Fin n → ℝ) (y : SDK n → ℝ)
    (a b : Fin n) :
    (y ᵥ* sdA F p σ) (Sum.inl (a, b)) = y (Sum.inl b) - y (Sum.inr (Sum.inl b)) +
      diagonal (fun a' => y (Sum.inr (Sum.inr (Sum.inl a')))) a b -
      ∑ q, sdChi F q * sdCoef p q (a, b) * (y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))) -
        y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q)))))) := by
  have hd : ∑ a', y (Sum.inr (Sum.inr (Sum.inl a'))) * (if (a, b) = (a', a') then 1 else 0) =
      diagonal (fun a' => y (Sum.inr (Sum.inr (Sum.inl a')))) a b := by
    rw [diagonal_apply]
    split_ifs with hab
    · subst hab
      simp
    · refine Finset.sum_eq_zero fun a' _ => ?_
      rw [if_neg]
      · simp
      · intro h
        simp only [Prod.mk.injEq] at h
        exact hab (h.1.trans h.2.symm)
  simp only [vecMul, dotProduct, sdA, Matrix.of_apply, sdRow, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr]
  rw [hd]
  simp only [mul_ite, mul_one, mul_zero, mul_neg, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const_zero, add_zero, mul_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have e1 : ∀ q : SDQ n, y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))) *
      (sdChi F q * sdCoef p q (a, b)) = sdChi F q * sdCoef p q (a, b) *
        y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))) := fun q => by ring
  have e2 : ∀ q : SDQ n, y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))) *
      (sdChi F q * sdCoef p q (a, b)) = sdChi F q * sdCoef p q (a, b) *
        y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))) := fun q => by ring
  simp only [e1, e2]
  ring

lemma sd_col2 (F : Finset (Finset (Fin n))) (p σ : Finset (Fin n) → Fin n → ℝ) (y : SDK n → ℝ) :
    (y ᵥ* sdA F p σ) (Sum.inr ()) = y (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) +
      ∑ q, sdChi F q * σ q.1 q.2 * (y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))) +
        y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q)))))) := by
  simp only [vecMul, dotProduct, sdA, Matrix.of_apply, sdRow, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr]
  simp only [mul_zero, Finset.sum_const_zero, zero_add, mul_one, Finset.univ_unique,
    Finset.sum_singleton, mul_add, Finset.sum_add_distrib]
  have e : ∀ (z : ℝ) (q : SDQ n), z * (sdChi F q * σ q.1 q.2) = sdChi F q * σ q.1 q.2 * z :=
    fun z q => by ring
  simp only [e]

lemma sd_objB (y : SDK n → ℝ) : sdB n ⬝ᵥ y = ∑ a, y (Sum.inr (Sum.inr (Sum.inl a))) := by
  simp [sdB, dotProduct, Fintype.sum_sum_type]

lemma sd_objC (Δ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : sdC n ⬝ᵥ sdX Δ t = t := by
  simp [sdC, sdX, dotProduct, Fintype.sum_sum_type]

lemma sd_max_sub (l : ℝ) : max l 0 - max (-l) 0 = l := by
  rcases le_total 0 l with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

lemma sd_max_add (l : ℝ) : max l 0 + max (-l) 0 = |l| := by
  rcases le_total 0 l with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]

/-- Weak duality (the certificate inequality), via the LP encoding. -/
lemma sd_weak (F : Finset (Finset (Fin n))) (p σ : Finset (Fin n) → Fin n → ℝ)
    (lam : Finset (Fin n) → Fin n → ℝ) (ν : Fin n → ℝ) (hdual : DualFeasible F p σ lam ν)
    (Δ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (hprimal : PrimalFeasible F p σ Δ t) :
    ∑ i, ν i ≤ t := by
  classical
  obtain ⟨hν, ⟨cv, hcv⟩, hnorm⟩ := hdual
  let y : SDK n → ℝ := Sum.elim (fun b => max (cv b) 0) (Sum.elim (fun b => max (-cv b) 0)
    (Sum.elim ν (Sum.elim (fun _ => 1 - ∑ S ∈ F.filter (fun S => 2 ≤ S.card), ∑ i ∈ S,
      σ S i * |lam S i|) (Sum.elim (fun q => max (lam q.1 q.2) 0)
        (fun q => max (-lam q.1 q.2) 0)))))
  have hy : ∀ k, 0 ≤ y k := by
    rintro (b | b | a | u | q | q)
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact hν a
    · show 0 ≤ 1 - _
      linarith
    · exact le_max_right _ _
    · exact le_max_right _ _
  have hyA : ∀ j, (y ᵥ* sdA F p σ) j = sdC n j := by
    rintro (⟨a, b⟩ | u)
    · rw [sd_col1]
      have h1 := hcv a b
      simp only [Matrix.sub_apply] at h1
      rw [sd_adj_eq] at h1
      simp only [y, Sum.elim_inl, Sum.elim_inr, sd_max_sub]
      have e : ∀ q : SDQ n, sdChi F q * sdCoef p q (a, b) * (lam q.1 q.2) =
          sdChi F q * (lam q.1 q.2 * sdCoef p q (a, b)) := fun q => by ring
      simp only [e]
      simp only [sdC, Sum.elim_inl, Pi.zero_apply]
      linarith
    · rw [sd_col2]
      simp only [y, Sum.elim_inl, Sum.elim_inr, sd_max_add, sdC]
      have e := sd_sum_chi F (fun q => σ q.1 q.2 * |lam q.1 q.2|)
      have e2 : ∀ q : SDQ n, sdChi F q * σ q.1 q.2 * |lam q.1 q.2| =
          sdChi F q * (σ q.1 q.2 * |lam q.1 q.2|) := fun q => by ring
      simp only [e2, e]
      ring
  have hx := sd_primal_of F p σ Δ t hprimal
  have key : sdC n ⬝ᵥ sdX Δ t = y ⬝ᵥ (sdA F p σ *ᵥ sdX Δ t) := by
    rw [dotProduct_mulVec]
    congr 1
    funext j
    exact (hyA j).symm
  have hle : y ⬝ᵥ sdB n ≤ y ⬝ᵥ (sdA F p σ *ᵥ sdX Δ t) :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hx k) (hy k)
  rw [sd_objC] at key
  have hb : y ⬝ᵥ sdB n = ∑ i, ν i := by
    rw [dotProduct_comm, sd_objB]
    rfl
  linarith

lemma sd_primal_feasible (hn : 2 ≤ n) (F : Finset (Finset (Fin n)))
    (p σ : Finset (Fin n) → Fin n → ℝ) (hσ : ∀ S i, 0 < σ S i) :
    ∃ Δ t, PrimalFeasible F p σ Δ t := by
  classical
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨Δ0, hΔ0perp, hΔ0diag⟩ : ∃ Δ0 : Matrix (Fin n) (Fin n) ℝ,
      InGaugePerp Δ0 ∧ ∀ i, 1 ≤ Δ0 i i := by
    refine ⟨fun a b => (n : ℝ) / (n - 1) * ((if a = b then 1 else 0) - (n : ℝ)⁻¹),
      fun b => ?_, fun a => ?_⟩
    · simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · simp only [if_true]
      have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (n : ℝ) ≠ 0 := by linarith
      field_simp
      rfl
  refine ⟨Δ0, ∑ q : SDQ n, |contrastEntry q.1 (p q.1) Δ0 q.2| / σ q.1 q.2, hΔ0perp, hΔ0diag,
    Finset.sum_nonneg fun q _ => div_nonneg (abs_nonneg _) (hσ _ _).le, fun S _ _ i _ => ?_⟩
  have hle : |contrastEntry S (p S) Δ0 i| / σ S i ≤
      ∑ q : SDQ n, |contrastEntry q.1 (p q.1) Δ0 q.2| / σ q.1 q.2 :=
    Finset.single_le_sum (f := fun q : SDQ n => |contrastEntry q.1 (p q.1) Δ0 q.2| / σ q.1 q.2)
      (fun q _ => div_nonneg (abs_nonneg _) (hσ _ _).le) (Finset.mem_univ (S, i))
  rwa [div_le_iff₀ (hσ S i)] at hle

end StrongDuality

variable {n : ℕ}

theorem thm_4_3_strong_duality_proof (hn : 2 ≤ n) (F : Finset (Finset (Fin n)))
    (p σ : Finset (Fin n) → Fin n → ℝ) (hσ : ∀ S i, 0 < σ S i) :
    ∃ (Δ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (lam : Finset (Fin n) → Fin n → ℝ) (ν : Fin n → ℝ),
      PrimalFeasible F p σ Δ t ∧ DualFeasible F p σ lam ν ∧ t = ∑ i, ν i ∧
        (∀ Δ' t', PrimalFeasible F p σ Δ' t' → t ≤ t') ∧
        ∀ lam' ν', DualFeasible F p σ lam' ν' → ∑ i, ν' i ≤ ∑ i, ν i := by
  classical
  obtain ⟨Δ0, t0, h0⟩ := sd_primal_feasible hn F p σ hσ
  have hD : ∃ y : SDK n → ℝ, (∀ k, 0 ≤ y k) ∧ ∀ j, (y ᵥ* sdA F p σ) j = sdC n j := by
    refine ⟨Sum.elim 0 (Sum.elim 0 (Sum.elim 0 (Sum.elim (fun _ => 1) 0))), ?_, ?_⟩
    · rintro (b | b | a | u | q | q) <;> simp
    · rintro (⟨a, b⟩ | u)
      · rw [sd_col1]
        simp [sdC]
      · rw [sd_col2]
        simp [sdC]
  obtain ⟨x, y, hx, hy, hyA, hxy⟩ :=
    lpDuality (sdA F p σ) (sdB n) (sdC n) ⟨sdX Δ0 t0, sd_primal_of F p σ Δ0 t0 h0⟩ hD
  set Δ : Matrix (Fin n) (Fin n) ℝ := fun a b => x (Sum.inl (a, b)) with hΔ
  set t : ℝ := x (Sum.inr ()) with ht
  have hxeq : x = sdX Δ t := by
    funext j
    rcases j with ⟨a, b⟩ | u
    · rfl
    · rfl
  rw [hxeq] at hx hxy
  have hpf : PrimalFeasible F p σ Δ t := sd_of_primal F p σ Δ t hx
  set lam : Finset (Fin n) → Fin n → ℝ := fun S i =>
    y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (S, i)))))) -
      y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (S, i)))))) with hlam
  set ν : Fin n → ℝ := fun a => y (Sum.inr (Sum.inr (Sum.inl a))) with hν
  have hdf : DualFeasible F p σ lam ν := by
    refine ⟨fun a => hy _, ⟨fun b => y (Sum.inl b) - y (Sum.inr (Sum.inl b)), fun a b => ?_⟩, ?_⟩
    · have h1 := hyA (Sum.inl (a, b))
      rw [sd_col1] at h1
      simp only [sdC, Sum.elim_inl, Pi.zero_apply] at h1
      simp only [Matrix.sub_apply, sd_adj_eq]
      have e : ∀ q : SDQ n, sdChi F q * (lam q.1 q.2 * sdCoef p q (a, b)) =
          sdChi F q * sdCoef p q (a, b) *
            (y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))) -
              y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q)))))) := fun q => by
        simp only [hlam]
        ring
      simp only [e]
      linarith
    · have h1 := hyA (Sum.inr ())
      rw [sd_col2] at h1
      simp only [sdC, Sum.elim_inr] at h1
      rw [← sd_sum_chi F (fun q => σ q.1 q.2 * |lam q.1 q.2|)]
      have hle : ∀ q : SDQ n, sdChi F q * (σ q.1 q.2 * |lam q.1 q.2|) ≤
          sdChi F q * σ q.1 q.2 * (y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))) +
            y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q)))))) := by
        intro q
        have hab : |lam q.1 q.2| ≤ y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))) +
            y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))) := by
          simp only [hlam]
          rw [abs_le]
          constructor <;> linarith [hy (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))),
            hy (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q)))))]
        have := mul_le_mul_of_nonneg_left hab
          (mul_nonneg (sdChi_nonneg F q) (hσ q.1 q.2).le)
        linarith
      have := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hle q
      linarith [hy (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))]
  have hobj : t ≤ ∑ i, ν i := by
    rw [sd_objC] at hxy
    rw [sd_objB] at hxy
    exact hxy
  have hge := sd_weak F p σ lam ν hdf Δ t hpf
  have heq : t = ∑ i, ν i := le_antisymm hobj hge
  refine ⟨Δ, t, lam, ν, hpf, hdf, heq, fun Δ' t' h' => ?_, fun lam' ν' h' => ?_⟩
  · rw [heq]
    exact sd_weak F p σ lam ν hdf Δ' t' h'
  · rw [← heq]
    exact sd_weak F p σ lam' ν' h' Δ t hpf

end SimplexGauge
