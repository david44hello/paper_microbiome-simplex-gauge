-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SimplexGauge.Defs.Basic
public import SimplexGauge.Proofs.Volterra
import SimplexGauge.Proofs.Interval
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Matrix
open scoped Matrix

namespace SimplexGauge
public section
variable {n : ℕ}

namespace Uniform

/-- Action of a scalar matrix plus a constant matrix. -/
theorem action (a b : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    ((a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • allOnes n) *ᵥ v) i =
      a * v i + b * ∑ j, v j := by
  rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
  simp [allOnes, mulVec, dotProduct]

theorem constant_eigenvector (a b : ℝ) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • allOnes n) *ᵥ ones n =
      (a + n * b) • ones n := by
  funext i
  rw [action]
  simp [ones, mul_comm]

theorem centered_action (a b : ℝ) (v : Fin n → ℝ) (hv : ∑ i, v i = 0) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • allOnes n) *ᵥ v = a • v := by
  funext i
  simp [action, hv]

theorem positive_definite {a b : ℝ} (ha : 0 < a) (hab : 0 < a + n * b) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • allOnes n).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · unfold Matrix.IsHermitian
    ext i j
    simp [allOnes, Matrix.one_apply, eq_comm]
  intro v hv
  have hvpos : 0 < ∑ i, v i ^ 2 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩
  rw [star_trivial]
  have hform : v ⬝ᵥ ((a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • allOnes n) *ᵥ v) =
      a * (∑ i, v i ^ 2) + b * (∑ i, v i) ^ 2 := by
    rw [sq (∑ i, v i), ← mul_assoc b, Finset.mul_sum _ _ a, Finset.mul_sum _ _ (b * _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [action]
    ring
  rw [hform]
  rcases le_total 0 b with hb | hb
  · exact add_pos_of_pos_of_nonneg (mul_pos ha hvpos) (mul_nonneg hb (sq_nonneg _))
  · have hcs : (∑ i, v i) ^ 2 ≤ n * ∑ i, v i ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := v)
    exact (mul_pos hab hvpos).trans_le (by
      linarith only [mul_le_mul_of_nonpos_left hcs hb])

theorem stable {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) : VGStable B := by
  refine ⟨1, fun _ => zero_lt_one, ?_⟩
  simpa using hB.add hB.transpose

theorem ind_sum (S : Finset (Fin n)) : ∑ i, ind S i = (S.card : ℝ) := by
  simp [ind]

theorem coexist {a b : ℝ} (ha : 0 < a) (hab : 0 < a + n * b) (S : Finset (Fin n)) :
    Coexisting (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • allOnes n) S := by
  have hcard : (S.card : ℝ) ≤ n := by
    exact_mod_cast (S.card_le_univ.trans_eq (Fintype.card_fin n))
  have hS : 0 < a + S.card * b := by
    rcases le_total 0 b with hb | hb
    · exact add_pos_of_pos_of_nonneg ha (mul_nonneg (by positivity) hb)
    · exact hab.trans_le (add_le_add_right (mul_le_mul_of_nonpos_right hcard hb) a)
  let k := (a + S.card * b)⁻¹
  have hk : 0 < k := inv_pos.mpr hS
  refine ⟨k • ind S, ⟨fun i => ?_, fun i hi => ?_⟩, fun i => ?_⟩
  · exact mul_nonneg hk.le (by unfold ind; split <;> simp)
  · have hiS : i ∈ S := by
      by_contra h
      simp [ind, h] at hi
    have hprod : k * (a + S.card * b) = 1 := inv_mul_cancel₀ hS.ne'
    rw [neg_mulVec, mulVec_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, action, ind_sum]
    simp [ind, hiS, ones, mul_comm b, hprod]
  · by_cases hi : i ∈ S <;> simp [ind, hi, hk]

theorem uniform_composition {a b : ℝ} (ha : 0 < a) {x : Fin n → ℝ}
    (hx : IsBEquilibrium (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • allOnes n) x)
    (hx0 : x ≠ 0) :
    composition x = ((Finset.univ.filter (fun i => x i ≠ 0)).card : ℝ)⁻¹ •
      ind (Finset.univ.filter (fun i => x i ≠ 0)) := by
  let k := (1 - b * ∑ i, x i) / a
  let S := Finset.univ.filter fun i => x i ≠ 0
  have hrep : x = k • ind S := by
    funext i
    by_cases h : x i = 0
    · simp [ind, S, h]
    · have he := Ray.on_support hx i h
      rw [action] at he
      simp [S, ind, h, k]
      exact (eq_div_iff ha.ne').mpr (by linarith)
  have hk : k ≠ 0 := by
    intro h
    exact hx0 (hrep.trans (by rw [h, zero_smul]))
  change composition x = (S.card : ℝ)⁻¹ • ind S
  rw [hrep]
  simp only [composition, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ind_sum,
    smul_smul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hk, mul_one]

end Uniform

theorem thm_2_2_2_twins_proof (hn : 2 ≤ n) (γ μ : ℝ) (hγ : 0 < γ) (hμ : 0 < μ) (hμn : μ < 1 / n) :
    gaugeB 1 (1 + γ • allOnes n) (-(γ + μ) • ones n) = 1 - μ • allOnes n ∧
      (∀ i j : Fin n, i ≠ j → (-(1 + γ • allOnes n)) i j = -γ ∧ (-(1 - μ • allOnes n)) i j = μ) ∧
      ((1 + γ • allOnes n) + (1 + γ • allOnes n)ᵀ).PosDef ∧
      ((1 - μ • allOnes n) + (1 - μ • allOnes n)ᵀ).PosDef ∧
      (1 + γ • allOnes n) *ᵥ ones n = (1 + n * γ) • ones n ∧
      (1 - μ • allOnes n) *ᵥ ones n = (1 - n * μ) • ones n ∧
      (∀ v : Fin n → ℝ, ∑ i, v i = 0 →
        (1 + γ • allOnes n) *ᵥ v = v ∧ (1 - μ • allOnes n) *ᵥ v = v) ∧
      (∀ S : Finset (Fin n), S.Nonempty →
        Coexisting (1 + γ • allOnes n) S ∧ Coexisting (1 - μ • allOnes n) S) ∧
      (∀ x, IsBEquilibrium (1 + γ • allOnes n) x → x ≠ 0 →
        composition x = ((Finset.univ.filter (fun i => x i ≠ 0)).card : ℝ)⁻¹ •
          ind (Finset.univ.filter (fun i => x i ≠ 0))) ∧
      (∀ x, IsBEquilibrium (1 - μ • allOnes n) x → x ≠ 0 →
        composition x = ((Finset.univ.filter (fun i => x i ≠ 0)).card : ℝ)⁻¹ •
          ind (Finset.univ.filter (fun i => x i ≠ 0))) ∧
      GaugeBijection (ones n) (-(1 + γ • allOnes n)) 1 (ones n) (-(γ + μ) • ones n) := by
  have _mutualism := hμ
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcomp : (0 : ℝ) < 1 + n * γ := by positivity
  have hmut : (0 : ℝ) < 1 + n * -μ := by
    linarith [(lt_div_iff₀ hn').mp hμn]
  have hc : (1 + γ • allOnes n).PosDef := by
    simpa using Uniform.positive_definite zero_lt_one hcomp
  have hm : (1 - μ • allOnes n).PosDef := by
    simpa [sub_eq_add_neg] using Uniform.positive_definite zero_lt_one hmut
  have hg : gaugeB 1 (1 + γ • allOnes n) (-(γ + μ) • ones n) = 1 - μ • allOnes n := by
    ext i j
    simp [gaugeB, ones, allOnes]
    ring
  refine ⟨hg, ?_, hc.add hc.transpose, hm.add hm.transpose, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    simp [allOnes, hij]
  · simpa using Uniform.constant_eigenvector (n := n) 1 γ
  · simpa [sub_eq_add_neg] using Uniform.constant_eigenvector (n := n) 1 (-μ)
  · intro v hv
    exact ⟨by simpa using Uniform.centered_action 1 γ v hv,
      by simpa [sub_eq_add_neg] using Uniform.centered_action 1 (-μ) v hv⟩
  · intro S _
    exact ⟨by simpa using Uniform.coexist zero_lt_one hcomp S,
      by simpa [sub_eq_add_neg] using Uniform.coexist zero_lt_one hmut S⟩
  · intro x hx hx0
    exact Uniform.uniform_composition (a := 1) (b := γ) zero_lt_one (by simpa using hx) hx0
  · intro x hx hx0
    exact Uniform.uniform_composition (a := 1) (b := -μ) zero_lt_one
      (by simpa [sub_eq_add_neg] using hx) hx0
  · exact (stable_unit_gauge zero_lt_one (Uniform.stable hc)
      (c := -(γ + μ) • ones n) (by rw [hg]; exact Uniform.stable hm)).2

end
end SimplexGauge
