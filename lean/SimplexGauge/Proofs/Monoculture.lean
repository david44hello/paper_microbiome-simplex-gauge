-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SimplexGauge.Defs.Basic
public import SimplexGauge.Proofs.Twins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Matrix
open scoped Matrix

namespace SimplexGauge
public section
variable {n : ℕ}

theorem mono_diagonal (B : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (i : Fin n) :
    monoRay B a i i = B i i := by
  simp [monoRay, gaugeB]
  ring

theorem mono_gauge (B : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) :
    gaugeA a (ones n) (ones n) ((1 - a) • fun j => B j j) (-B) = -monoRay B a := by
  ext i j
  simp [gaugeA, monoRay, gaugeB, ones]
  ring

theorem thm_3_1_ray_proof (B : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ i, 0 < B i i) (hB : ¬ IsGauge B) :
    (∀ α i, monoRay B α i i = B i i) ∧
      (∀ α, gaugeA α (ones n) (ones n) ((1 - α) • fun j => B j j) (-B) = -monoRay B α) ∧
      (∀ α β, monoRay B α = monoRay B β → α = β) ∧
      ∀ α ∈ admSet B, GaugeBijection (ones n) (-B) α (ones n) ((1 - α) • fun j => B j j) := by
  have _positive := hdiag
  refine ⟨mono_diagonal B, mono_gauge B, ?_, ?_⟩
  · intro a b hab
    by_contra hne
    apply hB
    refine ⟨fun j => B j j, fun i j => ?_⟩
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hab
    simp only [monoRay, gaugeB, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at h
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (a - b) * (B i j - B j j) = 0 by linarith only [h])).resolve_left
    exact sub_ne_zero.mpr hne
  · intro a ha
    exact (thm_2_1_bijection_iff_proof _ _ a ha.1 (ones n) _ (fun _ => zero_lt_one)).mpr ha.2

/-- On the uniform competitive example the ray is again a scalar matrix
plus a constant matrix. -/
theorem mono_uniform (n : ℕ) (γ a : ℝ) :
    monoRay (1 + γ • allOnes n) a = a • (1 : Matrix (Fin n) (Fin n) ℝ) +
      (1 + γ - a) • allOnes n := by
  ext i j
  simp [monoRay, gaugeB, allOnes]
  ring

theorem thm_3_1_2_competitive_proof (hn : 2 ≤ n) (γ : ℝ) (hγ : 0 < γ) (α : ℝ) (hα1 : 1 + γ < α)
    (hα2 : α < n * (1 + γ) / (n - 1)) :
    α ∈ admSet (1 + γ • allOnes n) ∧
      GaugeBijection (ones n) (-(1 + γ • allOnes n)) α (ones n)
        ((1 - α) • fun j => (1 + γ • allOnes n) j j) ∧
      (∀ i j : Fin n, i ≠ j → (-(1 + γ • allOnes n)) i j = -γ ∧
        (-monoRay (1 + γ • allOnes n) α) i j = α - 1 - γ ∧ 0 < α - 1 - γ) ∧
      (monoRay (1 + γ • allOnes n) α + (monoRay (1 + γ • allOnes n) α)ᵀ).PosDef ∧
      monoRay (1 + γ • allOnes n) α *ᵥ ones n = (n * (1 + γ) - (n - 1) * α) • ones n ∧
      (∀ v : Fin n → ℝ, ∑ i, v i = 0 → monoRay (1 + γ • allOnes n) α *ᵥ v = α • v) ∧
      ∀ i, (monoRay (1 + γ • allOnes n) α i i)⁻¹ = (1 + γ)⁻¹ := by
  have hn' : 0 < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n from hn))
  have ha : 0 < α := by linarith
  have hcomp : (0 : ℝ) < 1 + n * γ := by positivity
  have heig : 0 < α + n * (1 + γ - α) := by
    linarith only [(lt_div_iff₀ hn').mp hα2]
  have hc : (1 + γ • allOnes n).PosDef := by
    simpa using Uniform.positive_definite zero_lt_one hcomp
  have hm : (monoRay (1 + γ • allOnes n) α).PosDef := by
    rw [mono_uniform]
    exact Uniform.positive_definite ha heig
  obtain ⟨ha1, ha2⟩ := stable_unit_gauge (c := (1 - α) • fun j => (1 + γ • allOnes n) j j)
    ha (Uniform.stable hc) (Uniform.stable hm)
  refine ⟨⟨ha, ha1⟩, ha2, ?_, hm.add hm.transpose, ?_, ?_, ?_⟩
  · intro i j hij
    rw [mono_uniform]
    simp [allOnes, hij]
    constructor <;> linarith
  · rw [mono_uniform, Uniform.constant_eigenvector,
      show α + n * (1 + γ - α) = n * (1 + γ) - (n - 1) * α by ring]
  · intro v hv
    rw [mono_uniform, Uniform.centered_action _ _ v hv]
  · intro i
    rw [mono_diagonal]
    simp [allOnes]

end
end SimplexGauge
