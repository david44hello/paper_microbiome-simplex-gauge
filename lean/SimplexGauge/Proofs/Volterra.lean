-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SimplexGauge.Defs.Basic
public import SimplexGauge.Proofs.Gauge
public import SimplexGauge.Proofs.Trace
import SimplexGauge.Proofs.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Matrix
open scoped Matrix

namespace SimplexGauge
public section
variable {n : ℕ}

theorem gaugeB_action (B : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (c x : Fin n → ℝ)
    (i : Fin n) : (gaugeB a B c *ᵥ x) i = a * (B *ᵥ x) i + c ⬝ᵥ x := by
  simp only [gaugeB, Matrix.mulVec, Matrix.of_apply, dotProduct, add_mul, mul_assoc,
    Finset.sum_add_distrib, Finset.mul_sum]

theorem thm_2_2_1_positive_proof (B : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (c : Fin n → ℝ)
    (hst : VGStable (gaugeB α B c)) (x : Fin n → ℝ) (hx : IsBEquilibrium B x) (hne : x ≠ 0) :
    0 < α + c ⬝ᵥ x := by
  obtain ⟨d, hd, hpos⟩ := hst
  have hw := weighted_form hpos x hne
  have heq :
      (∑ i, d i * x i * (gaugeB α B c *ᵥ x) i) = (∑ i, d i * x i) * (α + c ⬝ᵥ x) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i = 0
    · simp [hi]
    · rw [gaugeB_action, Ray.on_support hx i hi, mul_one]
  rw [heq] at hw
  exact pos_of_mul_pos_right hw (Finset.sum_nonneg fun i _ => mul_nonneg (hd i).le (hx.1 i))

theorem normalized_equilibrium_of_positive {r x : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hr : ∀ i, 0 < r i) (hx : IsEquilibrium r A x) : IsBEquilibrium (normalized r A) x := by
  refine ⟨hx.1, fun i hi => ?_⟩
  have heq : (normalized r A *ᵥ x) i = -(A *ᵥ x) i / r i := by
    simp only [normalized, mulVec, dotProduct, Matrix.of_apply,
      ← Finset.sum_neg_distrib, neg_mul, div_mul_eq_mul_div]
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [neg_mulVec, Pi.neg_apply, heq]
  have h : -(A *ᵥ x) i = r i := by linarith [hx.2 i hi]
  rw [h, div_self (hr i).ne']
  simp [ones]

theorem inverse_gaugeB (B : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (ha : 0 < a)
    (c : Fin n → ℝ) : gaugeB a⁻¹ (gaugeB a B c) ((-a⁻¹) • c) = B := by
  ext i j
  simp only [gaugeB, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem thm_2_2_1_admissible_proof (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (hα : 0 < α) (s c : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hB : VGStable (normalized r A)) (hBt : VGStable (gaugeB α (normalized r A) c)) :
    TwoSidedAdmissible r A α s c ∧ GaugeBijection r A α s c := by
  have ha : TwoSidedAdmissible r A α s c := by
    constructor
    · intro x hx
      by_cases h0 : x = 0
      · simpa [h0] using hα
      exact thm_2_2_1_positive_proof _ _ _ hBt x (normalized_equilibrium_of_positive hr hx) h0
    · intro y hy
      by_cases h0 : y = 0
      · simp [h0]
      have hrt : ∀ i, 0 < gaugeR s r i := fun i => mul_pos (hs i) (hr i)
      have hyt := normalized_equilibrium_of_positive hrt hy
      rw [thm_2_1_normalized_proof r hr A α s c hs] at hyt
      have hinv : VGStable (gaugeB α⁻¹ (gaugeB α (normalized r A) c) ((-α⁻¹) • c)) := by
        rwa [inverse_gaugeB _ _ hα]
      have h := thm_2_2_1_positive_proof _ _ _ hinv y hyt h0
      rw [smul_dotProduct, smul_eq_mul, neg_mul, ← sub_eq_add_neg] at h
      exact pos_of_mul_pos_right (by rwa [mul_sub, mul_one]) (inv_pos.mpr hα).le
  exact ⟨ha, (thm_2_1_bijection_iff_proof r A α hα s c hs).mpr ha⟩

theorem stable_unit_gauge {B : Matrix (Fin n) (Fin n) ℝ} {a : ℝ} {c : Fin n → ℝ}
    (ha : 0 < a) (hB : VGStable B) (ht : VGStable (gaugeB a B c)) :
    TwoSidedAdmissible (ones n) (-B) a (ones n) c ∧
      GaugeBijection (ones n) (-B) a (ones n) c := by
  have hn : normalized (ones n) (-B) = B := by
    ext i j
    simp [normalized, ones]
  apply thm_2_2_1_admissible_proof (ones n) (fun _ => zero_lt_one) (-B) a ha (ones n) c
    (fun _ => zero_lt_one)
  · rwa [hn]
  · rwa [hn]

end
end SimplexGauge
