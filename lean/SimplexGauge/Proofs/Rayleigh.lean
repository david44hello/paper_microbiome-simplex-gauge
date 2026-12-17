-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SimplexGauge.Defs.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Matrix
open scoped Matrix

namespace SimplexGauge
public section
namespace Rayleigh

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem self_pos {x : ι → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

/-- A uniform bound by the sum of absolute matrix entries suffices
to take the infimum, with no symmetry requirement. -/
theorem quotient_bound (K : Matrix ι ι ℝ) (x : ι → ℝ) (hx : x ≠ 0) :
    -(∑ i, ∑ j, |K i j|) ≤ (x ⬝ᵥ (K *ᵥ x)) / (x ⬝ᵥ x) := by
  have diag (i : ι) : x i * x i ≤ x ⬝ᵥ x :=
    Finset.single_le_sum (f := fun j => x j * x j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [le_div_iff₀ (self_pos hx), neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  change _ ≤ x i * ∑ j, K i j * x j
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hij : |x i * x j| ≤ x ⬝ᵥ x := by
    rw [abs_le]
    constructor <;> nlinarith [diag i, diag j, sq_nonneg (x i - x j), sq_nonneg (x i + x j)]
  have h := neg_le_neg (mul_le_mul_of_nonneg_left hij (abs_nonneg (K i j)))
  rw [← abs_mul] at h
  exact h.trans ((neg_abs_le _).trans_eq (by ring))

theorem min_le (K : Matrix ι ι ℝ) (x : ι → ℝ) (hx : x ≠ 0) :
    lamMin K ≤ (x ⬝ᵥ (K *ᵥ x)) / (x ⬝ᵥ x) := by
  apply ciInf_le _ (⟨x, hx⟩ : {v : ι → ℝ // v ≠ 0})
  refine ⟨-(∑ i, ∑ j, |K i j|), ?_⟩
  rintro _ ⟨v, rfl⟩
  exact quotient_bound K v.val v.property

theorem pullback (K : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (x : κ → ℝ) :
    x ⬝ᵥ (Uᵀ * K * U) *ᵥ x = (U *ᵥ x) ⬝ᵥ (K *ᵥ (U *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]

theorem pullback_twice (K : Matrix ι ι ℝ) (Q : Matrix ι κ ℝ) (W : Matrix κ κ ℝ)
    (x : κ → ℝ) :
    x ⬝ᵥ (Wᵀ * (Qᵀ * K * Q) * W) *ᵥ x =
      (Q *ᵥ W *ᵥ x) ⬝ᵥ (K *ᵥ (Q *ᵥ W *ᵥ x)) := by
  rw [pullback, pullback]

variable {q m : ℕ}

/-- The whitened contrast columns together with the constant direction
form a basis. The coordinate map is injective between equal dimensions. -/
theorem decompose (hq : 2 ≤ q) (Q : Matrix (Fin q) (Fin (q - 1)) ℝ)
    (hQ : Qᵀ * Q = 1) (hone : Qᵀ *ᵥ ones q = 0)
    (D W : Matrix (Fin (q - 1)) (Fin (q - 1)) ℝ)
    (hW : Wᵀ * D * W = 1)
    (d : Fin q → ℝ) (hd : ∀ t : ℝ, d ≠ t • ones q) :
    ∃ x : Fin (q - 1) → ℝ, x ≠ 0 ∧ ∃ t : ℝ, d = Q *ᵥ W *ᵥ x + t • ones q := by
  let f : ((Fin (q - 1) → ℝ) × ℝ) →ₗ[ℝ] (Fin q → ℝ) :=
    { toFun := fun z => Q *ᵥ W *ᵥ z.1 + z.2 • ones q
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add, mulVec_add, add_smul]
        abel
      map_smul' := by
        intro c z
        simp [mulVec_smul, smul_add, smul_smul] }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, t⟩ hx
    change Q *ᵥ W *ᵥ x + t • ones q = 0 at hx
    have h := congrArg Qᵀ.mulVec hx
    rw [mulVec_add, mulVec_smul, hone, smul_zero, add_zero, mulVec_mulVec,
      hQ, one_mulVec, mulVec_zero] at h
    have hz := congrArg (Wᵀ * D).mulVec h
    rw [mulVec_mulVec, hW, one_mulVec, mulVec_zero] at hz
    subst x
    simp only [mulVec_zero, zero_add] at hx
    have ht := congrFun hx (⟨0, by omega⟩ : Fin q)
    simp [ones] at ht
    subst t
    rfl
  have hdim : Module.finrank ℝ ((Fin (q - 1) → ℝ) × ℝ) =
      Module.finrank ℝ (Fin q → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Module.finrank_pi]
    simp only [Fintype.card_fin]
    omega
  obtain ⟨⟨x,t⟩, h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj d
  change Q *ᵥ W *ᵥ x + t • ones q = d at h
  refine ⟨x, ?_, t, h.symm⟩
  rintro rfl
  exact hd t (by simpa using h.symm)

theorem cross_eval (u v : Fin m → Fin q → ℝ) (d : Fin q → ℝ) :
    d ⬝ᵥ (gramCross u v *ᵥ d) = ∑ a, (d ⬝ᵥ u a) * (d ⬝ᵥ v a) := by
  let X := Matrix.of u
  let Y := Matrix.of v
  have hg : gramCross u v = (1 / 2 : ℝ) • (Xᵀ * Y + Yᵀ * X) := by
    ext i j
    simp [gramCross, X, Y, Matrix.mul_apply, Finset.sum_add_distrib]
  rw [hg, smul_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_add, dotProduct_transpose_mulVec,
    dotProduct_transpose_mulVec, dotProduct_comm (Y *ᵥ d), ← two_mul,
    ← mul_assoc, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  change u a ⬝ᵥ d * (v a ⬝ᵥ d) = _
  rw [dotProduct_comm (u a), dotProduct_comm (v a)]

theorem rep_eval (u v : Fin m → Fin q → ℝ) (d : Fin q → ℝ) :
    d ⬝ᵥ (gramRep u v *ᵥ d) = (1 / 2) * ∑ a, (d ⬝ᵥ u a - d ⬝ᵥ v a) ^ 2 := by
  let X := Matrix.of (u - v)
  have hg : gramRep u v = (1 / 2 : ℝ) • (Xᵀ * X) := by
    ext i j
    simp [gramRep, X, Matrix.mul_apply]
  rw [hg, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, dotProduct_transpose_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  change ((u a - v a) ⬝ᵥ d) * ((u a - v a) ⬝ᵥ d) = _
  rw [dotProduct_comm _ d, dotProduct_sub, sq]

theorem mean_eval (u v : Fin m → Fin q → ℝ) (z : Fin q → ℝ) :
    z ⬝ᵥ meanU u v = (2 * m : ℝ)⁻¹ * ∑ a, (z ⬝ᵥ u a + z ⬝ᵥ v a) := by
  have hm : meanU u v = (2 * m : ℝ)⁻¹ • ∑ a, (u a + v a) := by
    ext j
    simp [meanU, Finset.sum_apply]
  rw [hm, dotProduct_smul, smul_eq_mul, dotProduct_sum]
  simp only [dotProduct_add]

theorem constant_shift (x z : Fin q → ℝ) (t : ℝ) (hx : ∑ i, x i = 1) :
    (z + t • ones q) ⬝ᵥ x = z ⬝ᵥ x + t := by
  rw [add_dotProduct, smul_dotProduct, show ones q = 1 from rfl, one_dotProduct,
    hx, smul_eq_mul, mul_one]

theorem rep_shift (u v : Fin m → Fin q → ℝ) (z : Fin q → ℝ) (t : ℝ)
    (hu : ∀ a, ∑ i, u a i = 1) (hv : ∀ a, ∑ i, v a i = 1) :
    (z + t • ones q) ⬝ᵥ (gramRep u v *ᵥ (z + t • ones q)) = z ⬝ᵥ (gramRep u v *ᵥ z) := by
  simp only [rep_eval, constant_shift _ _ _ (hu _), constant_shift _ _ _ (hv _),
    add_sub_add_right_eq_sub]

theorem schur_shift (u v : Fin m → Fin q → ℝ) (z : Fin q → ℝ) (t : ℝ)
    (hm : 0 < m) (hu : ∀ a, ∑ i, u a i = 1) (hv : ∀ a, ∑ i, v a i = 1) :
    z ⬝ᵥ (schurCross u v *ᵥ z) ≤
      (z + t • ones q) ⬝ᵥ (gramCross u v *ᵥ (z + t • ones q)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmean : ∑ a, (z ⬝ᵥ u a + z ⬝ᵥ v a) = (2 * m : ℝ) * (z ⬝ᵥ meanU u v) := by
    rw [mean_eval, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have heq : (z + t • ones q) ⬝ᵥ (gramCross u v *ᵥ (z + t • ones q)) =
      z ⬝ᵥ (gramCross u v *ᵥ z) + t * (2 * m * (z ⬝ᵥ meanU u v)) + m * t ^ 2 := by
    rw [cross_eval, cross_eval, ← hmean, show (m : ℝ) * t ^ 2 = ∑ _ : Fin m, t ^ 2 by simp,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [constant_shift _ _ _ (hu a), constant_shift _ _ _ (hv a)]
    ring
  rw [heq, schurCross, sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (meanU u v)]
  linarith only [mul_nonneg hm'.le (sq_nonneg (z ⬝ᵥ meanU u v + t))]

theorem rotated (u v : Fin m → ℝ)
    (hp : 0 < (1 / 2 : ℝ) * ∑ a, (u a - v a) ^ 2) :
    (∑ a, u a * v a) / ((1 / 2) * ∑ a, (u a - v a) ^ 2) =
      (1 / 2) * ((∑ a, ((u a + v a) / Real.sqrt 2) ^ 2) /
          (∑ a, ((u a - v a) / Real.sqrt 2) ^ 2) - 1) := by
  have hs (w : Fin m → ℝ) :
      (∑ a, (w a / Real.sqrt 2) ^ 2) = (1 / 2) * ∑ a, w a ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have huv : ((1 / 2 : ℝ) * ∑ a, (u a + v a) ^ 2) =
      2 * (∑ a, u a * v a) + (1 / 2) * ∑ a, (u a - v a) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hs (fun a => u a + v a), hs (fun a => u a - v a), huv,
    add_div, div_self hp.ne', add_sub_cancel_right]
  ring

end Rayleigh

open Rayleigh

theorem thm_4_4_1_rayleigh_proof {m q : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (Qp : Matrix (Fin q) (Fin (q - 1)) ℝ) (hQo : Qpᵀ * Qp = 1) (hQ1 : Qpᵀ *ᵥ ones q = 0)
    (ustar η₁ η₂ : Fin m → Fin q → ℝ)
    (hsum1 : ∀ a, ∑ j, (ustar a + η₁ a) j = 1) (hsum2 : ∀ a, ∑ j, (ustar a + η₂ a) j = 1)
    (d : Fin q → ℝ) (hd : ∀ a, d ⬝ᵥ ustar a = 0) (hd1 : ∀ t : ℝ, d ≠ t • ones q)
    (hD : (Qpᵀ * gramRep (ustar + η₁) (ustar + η₂) * Qp).PosDef)
    (W : Matrix (Fin (q - 1)) (Fin (q - 1)) ℝ)
    (hW : Wᵀ * (Qpᵀ * gramRep (ustar + η₁) (ustar + η₂) * Qp) * W = 1) :
    lamMin (Wᵀ * (Qpᵀ * schurCross (ustar + η₁) (ustar + η₂) * Qp) * W) ≤
        (d ⬝ᵥ (gramCross (ustar + η₁) (ustar + η₂) *ᵥ d)) /
          (d ⬝ᵥ (gramRep (ustar + η₁) (ustar + η₂) *ᵥ d)) ∧
      (d ⬝ᵥ (gramCross (ustar + η₁) (ustar + η₂) *ᵥ d)) /
          (d ⬝ᵥ (gramRep (ustar + η₁) (ustar + η₂) *ᵥ d)) =
        (∑ a, (d ⬝ᵥ η₁ a) * (d ⬝ᵥ η₂ a)) / ((1 / 2) * ∑ a, (d ⬝ᵥ η₁ a - d ⬝ᵥ η₂ a) ^ 2) ∧
      (∑ a, (d ⬝ᵥ η₁ a) * (d ⬝ᵥ η₂ a)) / ((1 / 2) * ∑ a, (d ⬝ᵥ η₁ a - d ⬝ᵥ η₂ a) ^ 2) =
        (1 / 2) * ((∑ a, ((d ⬝ᵥ η₁ a + d ⬝ᵥ η₂ a) / Real.sqrt 2) ^ 2) /
          (∑ a, ((d ⬝ᵥ η₁ a - d ⬝ᵥ η₂ a) / Real.sqrt 2) ^ 2) - 1) := by
  let u := ustar + η₁
  let v := ustar + η₂
  let D := gramRep u v
  let H := schurCross u v
  let K := Wᵀ * (Qpᵀ * H * Qp) * W
  have _positive := hD
  obtain ⟨x, hx, t, hdect⟩ := decompose hq Qp hQo hQ1 (Qpᵀ * D * Qp) W hW d hd1
  let z := Qp *ᵥ W *ᵥ x
  have hden : d ⬝ᵥ (D *ᵥ d) = x ⬝ᵥ x := by
    rw [hdect, rep_shift u v z t hsum1 hsum2, ← pullback_twice, hW, one_mulVec]
  have hpos : 0 < d ⬝ᵥ (D *ᵥ d) := hden.symm ▸ self_pos hx
  have hnum : x ⬝ᵥ (K *ᵥ x) ≤ d ⬝ᵥ (gramCross u v *ᵥ d) := by
    rw [hdect, pullback_twice]
    exact schur_shift u v z t hm hsum1 hsum2
  have h1 (a) : d ⬝ᵥ u a = d ⬝ᵥ η₁ a := by simp [u, dotProduct_add, hd]
  have h2 (a) : d ⬝ᵥ v a = d ⬝ᵥ η₂ a := by simp [v, dotProduct_add, hd]
  have hrep : d ⬝ᵥ (D *ᵥ d) = (1 / 2) * ∑ a, (d ⬝ᵥ η₁ a - d ⬝ᵥ η₂ a) ^ 2 := by
    simp only [D, rep_eval, h1, h2]
  refine ⟨(min_le K x hx).trans ?_, ?_, ?_⟩
  · rw [← hden]
    exact div_le_div_of_nonneg_right hnum hpos.le
  · change (d ⬝ᵥ (gramCross u v *ᵥ d)) / (d ⬝ᵥ (D *ᵥ d)) = _
    simp only [hrep, cross_eval, h1, h2]
  · rw [hrep] at hpos
    exact rotated (fun a => d ⬝ᵥ η₁ a) (fun a => d ⬝ᵥ η₂ a) hpos

end
end SimplexGauge
