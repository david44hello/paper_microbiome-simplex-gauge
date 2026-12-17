-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SimplexGauge.Defs.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Matrix
open scoped Matrix

namespace SimplexGauge
public section
variable {n : ℕ}

namespace Calibration
open Filter Topology

variable {m k : ℕ} {Q : Matrix (Fin m) (Fin n ⊕ Unit) ℝ}
    {y : Fin m → ℝ} {R : Matrix (Fin k) (Fin n ⊕ Unit) ℝ}

/-- Along a null direction the equations stay fixed and the finitely many
strict inequalities persist in a neighborhood of the origin. -/
theorem along_kernel {z v : Fin n ⊕ Unit → ℝ}
    (hz : z ∈ calibFiber Q y R) (hv : Q *ᵥ v = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, z + t • v ∈ calibFiber Q y R := by
  have stay (a b : ℝ) (ha : 0 < a) : ∀ᶠ t : ℝ in 𝓝 0, 0 < a + t * b := by
    have hc : Continuous fun t : ℝ => a + t * b := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using ha))
  have hR : ∀ᶠ t : ℝ in 𝓝 0, ∀ s, 0 < (R *ᵥ z) s + t * (R *ᵥ v) s :=
    eventually_all.mpr fun s => stay _ _ (hz.2.2 s)
  refine ((stay _ (v (Sum.inr ())) hz.2.1).and hR).mono ?_
  rintro t ⟨ha, ht⟩
  refine ⟨?_, ha, ?_⟩
  · rw [mulVec_add, mulVec_smul, hv, smul_zero, add_zero, hz.1]
  · rw [mulVec_add, mulVec_smul]
    exact ht

/-- Every admissible value admits a strictly smaller and a strictly larger
value when the entry varies along the kernel. -/
theorem straddle {z v : Fin n ⊕ Unit → ℝ}
    (Δ : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (hz : z ∈ calibFiber Q y R) (hv : Q *ᵥ v = 0) (he : fiberEntry Δ i j v ≠ 0) :
    ∃ u ∈ calibFiber Q y R, ∃ w ∈ calibFiber Q y R,
      fiberEntry Δ i j u < fiberEntry Δ i j z ∧ fiberEntry Δ i j z < fiberEntry Δ i j w := by
  let v' := (fiberEntry Δ i j v)⁻¹ • v
  have hv' : Q *ᵥ v' = 0 := by simp [v', mulVec_smul, hv]
  have hshift (t : ℝ) :
      fiberEntry Δ i j (z + t • v') = fiberEntry Δ i j z + t := by
    have he' : fiberEntry Δ i j v' = 1 := by
      rw [show fiberEntry Δ i j v' =
        (fiberEntry Δ i j v)⁻¹ * fiberEntry Δ i j v by
          simp only [fiberEntry, v', Pi.smul_apply, smul_eq_mul]
          ring]
      exact inv_mul_cancel₀ he
    calc
      _ = fiberEntry Δ i j z + t * fiberEntry Δ i j v' := by
        simp only [fiberEntry, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      _ = _ := by rw [he', mul_one]
  have h := along_kernel hz hv'
  obtain ⟨ε, hε, hh⟩ := Metric.mem_nhds_iff.mp h
  have hsmall : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hneg : -(ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    simpa [Metric.mem_ball, Real.dist_eq] using hsmall
  refine ⟨_, hh hneg, _, hh hsmall, ?_, ?_⟩ <;> rw [hshift] <;> linarith

theorem crossing {u v : Fin n ⊕ Unit → ℝ}
    (Δ : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (hu : u ∈ calibFiber Q y R) (hv : v ∈ calibFiber Q y R)
    (hneg : fiberEntry Δ i j u < 0) (hpos : 0 < fiberEntry Δ i j v) :
    ∃ z ∈ calibFiber Q y R, fiberEntry Δ i j z = 0 := by
  let a := fiberEntry Δ i j v
  let b := -fiberEntry Δ i j u
  have ha : 0 < a := hpos
  have hb : 0 < b := neg_pos.mpr hneg
  have hp := add_pos ha hb
  refine ⟨(a + b)⁻¹ • (a • u + b • v), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [mulVec_smul, mulVec_add, mulVec_smul, mulVec_smul, hu.1, hv.1, ← add_smul,
      inv_smul_smul₀ hp.ne']
  · exact mul_pos (inv_pos.mpr hp) (add_pos (mul_pos ha hu.2.1) (mul_pos hb hv.2.1))
  · intro s
    rw [mulVec_smul, mulVec_add, mulVec_smul, mulVec_smul]
    exact mul_pos (inv_pos.mpr hp) (add_pos (mul_pos ha (hu.2.2 s)) (mul_pos hb (hv.2.2 s)))
  · simp only [fiberEntry, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
    ring

end Calibration

theorem thm_3_2_2_sign_ambiguity_proof {m k : ℕ} (Q : Matrix (Fin m) (Fin n ⊕ Unit) ℝ) (y : Fin m → ℝ)
    (R : Matrix (Fin k) (Fin n ⊕ Unit) ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (hker : ∃ v, Q *ᵥ v = 0 ∧ fiberEntry Δ i j v ≠ 0) :
    ((calibFiber Q y R).Nonempty →
        ∃ θ₁ ∈ calibFiber Q y R, ∃ θ₂ ∈ calibFiber Q y R, fiberEntry Δ i j θ₁ ≠ fiberEntry Δ i j θ₂) ∧
      ((∃ θ₁ ∈ calibFiber Q y R, ∃ θ₂ ∈ calibFiber Q y R,
          fiberEntry Δ i j θ₁ < 0 ∧ 0 < fiberEntry Δ i j θ₂) ↔
        ∃ θ ∈ calibFiber Q y R, fiberEntry Δ i j θ = 0) := by
  obtain ⟨v, hv, he⟩ := hker
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨u, hu, w, hw, h1, h2⟩ := Calibration.straddle Δ i j hz hv he
    exact ⟨u, hu, w, hw, (h1.trans h2).ne⟩
  · constructor
    · rintro ⟨u, hu, w, hw, hneg, hpos⟩
      exact Calibration.crossing Δ i j hu hw hneg hpos
    · rintro ⟨z, hz, hz0⟩
      simpa only [hz0] using Calibration.straddle Δ i j hz hv he

end
end SimplexGauge
