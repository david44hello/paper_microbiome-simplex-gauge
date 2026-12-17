-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SimplexGauge.Defs.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Positivity

open Matrix
open scoped Matrix

namespace SimplexGauge.RowSelection
public section

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]
    {Q : Matrix ρ ι ℝ} {A : Matrix ι ι ℝ}

/-- A square block of maximum absolute determinant is nonsingular
as soon as the whole design has full column rank. -/
theorem det_ne_zero_of_max
    (hr : Q.rank = Fintype.card ι)
    (hm : ∀ f : ι → ρ, Function.Injective f → |(Q.submatrix f id).det| ≤ |A.det|) :
    A.det ≠ 0 := by
  classical
  obtain ⟨κ, f, hf, hs, hi⟩ := exists_linearIndependent' ℝ Q.row
  let : Fintype κ := Fintype.ofInjective f hf
  have hc : Fintype.card ι = Fintype.card κ := by
    rw [← hr, Q.rank_eq_finrank_span_row, ← hs]
    exact (linearIndependent_iff_card_eq_finrank_span.mp hi).symm
  let e : ι ≃ κ := Fintype.equivOfCardEq hc
  have hl : LinearIndependent ℝ (Q.submatrix (f ∘ e) id).row := hi.comp e e.injective
  have hn := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hl)
  exact abs_pos.mp ((abs_pos.mpr hn.ne_zero).trans_le (hm _ (hf.comp e.injective)))

omit [Fintype ρ] in
/-- A row replacement either repeats a row or yields another candidate block. -/
theorem update_bound (f : ι → ρ)
    (hm : ∀ g : ι → ρ, Function.Injective g → |(Q.submatrix g id).det| ≤ |A.det|)
    (ha : A = Q.submatrix f id) (r : ρ) (j : ι) :
    |(A.updateRow j (Q r)).det| ≤ |A.det| := by
  let g := Function.update f j r
  have hm' : A.updateRow j (Q r) = Q.submatrix g id := by
    ext i k
    by_cases h : i = j
    · subst i
      simp [g]
    · simp [ha, g, h]
  rw [hm']
  by_cases h : (Q.submatrix g id).det = 0
  · simp [h]
  apply hm
  intro i k hik
  apply (Matrix.linearIndependent_rows_of_det_ne_zero h).injective
  change Q (g i) = Q (g k)
  rw [hik]

omit [Fintype ρ] in
/-- Every row of the design has coefficients bounded by one in the chosen basis. -/
theorem coefficient_bound (hn : A.det ≠ 0)
    (hm : ∀ (r : ρ) (j : ι), |(A.updateRow j (Q r)).det| ≤ |A.det|)
    (r : ρ) (j : ι) : |(Q * A⁻¹) r j| ≤ 1 := by
  let C := Q * A⁻¹
  have he : C * A = Q := by
    rw [show C = Q * A⁻¹ from rfl, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn), Matrix.mul_one]
  have hr : Q r = ∑ k, C r k • A k := by
    rw [← Matrix.vecMul_eq_sum]
    exact congrArg (fun M : Matrix ρ ι ℝ => M r) he.symm
  have h := hm r j
  rw [hr, Matrix.det_updateRow_sum, smul_eq_mul, abs_mul] at h
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (abs_pos.mpr hn)

omit [DecidableEq ι] in
/-- Pointwise squared-norm estimate, without a choice of singular vectors. -/
theorem sq_bound (C : Matrix ρ ι ℝ)
    (he : C * A = Q) (hc : ∀ (r : ρ) (j : ι), |C r j| ≤ 1) (x : ι → ℝ) :
    (∑ r, ((Q *ᵥ x) r) ^ 2) ≤
      (Fintype.card ρ : ℝ) * Fintype.card ι * ∑ j, ((A *ᵥ x) j) ^ 2 := by
  rw [← he, ← mulVec_mulVec, mul_assoc]
  have hrow (r : ρ) : ((C *ᵥ (A *ᵥ x)) r) ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ j, ((A *ᵥ x) j) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun j => C r j * (A *ᵥ x) j)
    rw [Finset.card_univ] at hcs
    refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity))
    intro j _
    rw [mul_pow]
    have hj : C r j ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hc r j)
    exact mul_le_of_le_one_left (sq_nonneg _) hj
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun r _ => hrow r)

theorem max_volume_sq (f : ι → ρ) (hr : Q.rank = Fintype.card ι)
    (hm : ∀ g : ι → ρ, Function.Injective g → |(Q.submatrix g id).det| ≤ |A.det|)
    (ha : A = Q.submatrix f id) (x : ι → ℝ) :
    (∑ r, ((Q *ᵥ x) r) ^ 2) ≤
      (Fintype.card ρ : ℝ) * Fintype.card ι * ∑ j, ((A *ᵥ x) j) ^ 2 := by
  have hn := det_ne_zero_of_max hr hm
  apply sq_bound (Q * A⁻¹) _ (coefficient_bound hn (update_bound f hm ha))
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn), Matrix.mul_one]


/-- A least stretch bound from all pointwise estimates on nonzero vectors. -/
theorem max_volume_smin [Nonempty ι] [Nonempty ρ]
    (f : ι → ρ) (hr : Q.rank = Fintype.card ι)
    (hm : ∀ g : ι → ρ, Function.Injective g → |(Q.submatrix g id).det| ≤ |A.det|)
    (ha : A = Q.submatrix f id) (c : ℝ)
    (hc : c ≤ smin Q / Real.sqrt (Fintype.card ρ)) :
    smin Q / Real.sqrt ((Fintype.card ρ : ℝ) * Fintype.card ι) ≤ smin A ∧
    c / Real.sqrt (Fintype.card ι) ≤
      smin Q / Real.sqrt ((Fintype.card ρ : ℝ) * Fintype.card ι) := by
  have hρ : 0 < (Fintype.card ρ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hι : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · let : Nonempty {v : ι → ℝ // v ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
    refine le_ciInf fun x => ?_
    have lower : smin Q ≤ l2norm (Q *ᵥ x.val) / l2norm x.val := by
      apply ciInf_le _ x
      refine ⟨0, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    refine (div_le_div_of_nonneg_right lower (Real.sqrt_nonneg _)).trans ?_
    rw [div_right_comm]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [div_le_iff₀ (by positivity), mul_comm]
    unfold l2norm dotProduct
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    simpa only [sq] using max_volume_sq f hr hm ha x.val
  · rw [Real.sqrt_mul hρ.le, ← div_div]
    exact div_le_div_of_nonneg_right hc (Real.sqrt_nonneg _)

end
end SimplexGauge.RowSelection

namespace SimplexGauge
public section
variable {n : ℕ}

theorem cor_3_4_maxvol_proof {N d : ℕ} (Q : Matrix (Fin N) (Fin d) ℝ) (hQ : Q.rank = d) (c0 : ℝ)
    (hc0 : 0 < c0) (hsmin : c0 ≤ smin Q / Real.sqrt N) (e : Fin d ↪ Fin N)
    (hmax : ∀ e' : Fin d ↪ Fin N, |(Q.submatrix e' id).det| ≤ |(Q.submatrix e id).det|) :
    smin Q / Real.sqrt (N * d) ≤ smin (Q.submatrix e id) ∧
      c0 / Real.sqrt d ≤ smin Q / Real.sqrt (N * d) := by
  have hd : 0 < d := by
    by_contra! hd
    obtain rfl := Nat.eq_zero_of_le_zero hd
    let : IsEmpty {x : Fin 0 → ℝ // x ≠ 0} :=
      ⟨fun x => x.property (Subsingleton.elim _ _)⟩
    have hzero : smin Q = 0 := by
      unfold smin iInf
      rw [Set.range_eq_empty, Real.sInf_empty]
    rw [hzero, zero_div] at hsmin
    exact hc0.not_ge hsmin
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let : Nonempty (Fin N) := ⟨e ⟨0, hd⟩⟩
  have hm (g : Fin d → Fin N) (hg : Function.Injective g) :
      |(Q.submatrix g id).det| ≤ |(Q.submatrix e id).det| := hmax ⟨g, hg⟩
  simpa only [Fintype.card_fin] using
    RowSelection.max_volume_smin e (by simpa using hQ) hm rfl c0 (by simpa using hsmin)

end
end SimplexGauge
