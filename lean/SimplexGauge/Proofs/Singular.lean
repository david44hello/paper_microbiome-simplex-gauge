-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SimplexGauge.Defs.Basic
import SimplexGauge.Proofs.Monoculture
import SimplexGauge.Proofs.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Matrix
open scoped Matrix

namespace SimplexGauge
public section
variable {n : ℕ}

namespace Singular

/-- A nonzero equilibrium has exactly one nonzero coordinate, equal to one. -/
theorem sum_eq_one (x : Fin 2 → ℝ) (hx : IsBEquilibrium !![(1 : ℝ), -1; -1, 1] x)
    (hne : x ≠ 0) : x 0 + x 1 = 1 := by
  have h0 := Ray.on_support hx 0
  have h1 := Ray.on_support hx 1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := by
      intro h
      apply hne
      funext i
      fin_cases i <;> assumption
    linarith [h1 hx1]
  by_cases hx1 : x 1 = 0
  · linarith [h0 hx0]
  linarith [h0 hx0, h1 hx1]

theorem extra_equilibrium (a : ℝ) (ha : a < 1) :
    IsBEquilibrium (monoRay !![(1 : ℝ), -1; -1, 1] a) ((2 - 2 * a)⁻¹ • ones 2) ∧
    0 < (2 - 2 * a)⁻¹ := by
  have hpos : 0 < 2 - 2 * a := by linarith
  have h := mul_inv_cancel₀ hpos.ne'
  refine ⟨⟨fun i => ?_, fun i _ => ?_⟩, inv_pos.mpr hpos⟩
  · simpa [ones] using (inv_pos.mpr hpos).le
  · rw [neg_mulVec, Pi.neg_apply]
    fin_cases i <;> simp [monoRay, gaugeB, ones, mulVec, dotProduct, Fin.sum_univ_two] <;>
      linarith only [h]

end Singular

theorem thm_3_1_singular_example_proof :
    ¬ IsGauge !![(1 : ℝ), -1; -1, 1] ∧
      (∀ α : ℝ, 0 < α → α < 1 →
        IsBEquilibrium (monoRay !![(1 : ℝ), -1; -1, 1] α) ((2 - 2 * α)⁻¹ • ones 2) ∧
          0 < (2 - 2 * α)⁻¹) ∧
      admSet !![(1 : ℝ), -1; -1, 1] = Set.Ici 1 := by
  refine ⟨?_, fun a _ ha => Singular.extra_equilibrium a ha, ?_⟩
  · rintro ⟨c, hc⟩
    have h := (hc 0 0).trans (hc 1 0).symm
    norm_num at h
  ext a
  constructor
  · intro ha
    by_contra! h
    have hlt : a < 1 := lt_of_not_ge h
    have hy := (Singular.extra_equilibrium a hlt).1
    have hback := ha.2.2 ((2 - 2 * a)⁻¹ • ones 2)
    rw [mono_gauge, show gaugeR (ones 2) (ones 2) = ones 2 by ext; simp [gaugeR, ones]] at hback
    specialize hback hy
    simp [dotProduct, Fin.sum_univ_two, ones] at hback
    have heq := mul_inv_cancel₀ (show 2 - 2 * a ≠ 0 by linarith)
    linarith
  · intro h
    change 1 ≤ a at h
    refine ⟨by linarith, ?_, ?_⟩
    · intro x hx
      by_cases hz : x = 0
      · simp [hz]; linarith
      have hs := Singular.sum_eq_one x hx hz
      rw [smul_dotProduct, smul_eq_mul]
      simp [dotProduct, Fin.sum_univ_two, hs]
    · intro y hy
      rw [smul_dotProduct, smul_eq_mul]
      have hsum : 0 ≤ (fun j => !![(1 : ℝ), -1; -1, 1] j j) ⬝ᵥ y := by
        simpa [dotProduct, Fin.sum_univ_two] using add_nonneg (hy.1 0) (hy.1 1)
      exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hsum).trans_lt
        zero_lt_one)

end
end SimplexGauge
