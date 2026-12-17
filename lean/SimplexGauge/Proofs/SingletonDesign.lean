-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SimplexGauge.Defs.Basic
public import SimplexGauge.Proofs.FiberSigns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open Matrix
open scoped Matrix

namespace SimplexGauge
public section
variable {n : ℕ}

namespace Calibration

theorem row_action {m : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ) (S : Fin m → Finset (Fin n))
    (P : Fin m → Fin n → ℝ) (c : Fin n → ℝ) (a : ℝ) (b : Fin m) :
    (designQ Δ S P *ᵥ theta c a) b =
      (P b ⬝ᵥ c) + ((S b).card : ℝ)⁻¹ * (∑ i ∈ S b, (Δ *ᵥ P b) i) * a := by
  simp [designQ, theta, mulVec, dotProduct, Fintype.sum_sum_type]

theorem row_average {m : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ) (S : Fin m → Finset (Fin n))
    (P : Fin m → Fin n → ℝ) (c : Fin n → ℝ) (a : ℝ) (b : Fin m) (hb : (S b).Nonempty) :
    (designQ Δ S P *ᵥ theta c a) b =
      ((S b).card : ℝ)⁻¹ * ∑ i ∈ S b, (gaugeB a Δ c *ᵥ P b) i := by
  have ha (i : Fin n) : (gaugeB a Δ c *ᵥ P b) i = a * (Δ *ᵥ P b) i + P b ⬝ᵥ c := by
    rw [dotProduct_comm (P b) c]
    simp only [gaugeB, Matrix.mulVec, Matrix.of_apply, dotProduct, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum]
  rw [row_action]
  simp only [ha, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hcard : (0 : ℝ) < (S b).card := by exact_mod_cast hb.card_pos
  field_simp
  ring

theorem singleton_composition (w : Fin n → ℝ) (hw : ∀ j, 0 < w j)
    (γ : ℝ) (hγ : 0 < γ) (a : Fin n) :
    obsComposition w (fun l => if l = a then (1 + γ)⁻¹ else 0) = Pi.single a 1 := by
  have hsum : ∑ j, w j * (if j = a then (1 + γ)⁻¹ else 0) = w a * (1 + γ)⁻¹ := by
    simp [mul_ite]
  funext j
  simp only [obsComposition, composition, hsum, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = a
  · subst j
    simp only [↓reduceIte, Pi.single_eq_same]
    exact inv_mul_cancel₀ (mul_pos (hw a) (inv_pos.mpr (by positivity : 0 < 1 + γ))).ne'
  · simp [hj]

theorem singleton_action (Δ : Matrix (Fin n) (Fin n) ℝ)
    (P : Fin n → Fin n → ℝ) (hP : ∀ a, P a = Pi.single a 1)
    (c : Fin n → ℝ) (a : ℝ) (i : Fin n) :
    (designQ Δ (fun j => {j}) P *ᵥ theta c a) i = c i + Δ i i * a := by
  rw [row_action, hP]
  simp

theorem contrast_diff (w : Fin n → ℝ) (γ κ : ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ)
    (hΔ : projPerp (biasMatrix (1 + γ • allOnes n) w) = κ • Δ) (i j : Fin n) (hij : i ≠ j) :
    κ * (Δ i j - Δ j j) = -(w j)⁻¹ := by
  rw [mul_sub]
  change (κ • Δ) i j - (κ • Δ) j j = _
  rw [← hΔ]
  simp [projPerp, biasMatrix, hij, allOnes, div_eq_mul_inv]
  ring

theorem observed_positive (w : Fin n → ℝ) (hw : ∀ j, 0 < w j)
    (γ : ℝ) (hγ : 0 < γ) (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) :
    0 < obsComposition w (((1 + γ * S.card)⁻¹ : ℝ) • ind S) i := by
  have hpos : 0 < (1 + γ * S.card)⁻¹ := by positivity
  let x := ((1 + γ * S.card)⁻¹ : ℝ) • ind S
  have hx : 0 < w i * x i := mul_pos (hw i) (by simpa [x, ind, hi] using hpos)
  have hsum : 0 < ∑ j, w j * x j := by
    apply Finset.sum_pos' _ ⟨i, Finset.mem_univ _, hx⟩
    exact fun j _ => mul_nonneg (hw j).le
      (mul_nonneg hpos.le (show 0 ≤ ind S j by unfold ind; split <;> simp))
  exact mul_pos (inv_pos.mpr hsum) hx

end Calibration

open Calibration

theorem thm_3_2_2_comp_example_proof (hn : 2 ≤ n) (γ : ℝ) (hγ : 0 < γ) (w : Fin n → ℝ)
    (hw : ∀ j, 0 < w j) (wsp κ : ℝ) (hwsp : 0 < wsp) (hκ : 0 < κ) (Δ : Matrix (Fin n) (Fin n) ℝ)
    (hΔ : projPerp (biasMatrix (1 + γ • allOnes n) w) = κ • Δ) {k : ℕ}
    (T : Fin k → Finset (Fin n)) (hT : ∀ b, (T b).Nonempty) :
    (designQ Δ (fun a : Fin n => {a})
        (fun a => obsComposition w (fun l => if l = a then (1 + γ)⁻¹ else 0))).rank = n ∧
      ∀ i j : Fin n, i ≠ j →
        ∃ θ₁ ∈ calibFiber (designQ Δ (fun a : Fin n => {a})
            (fun a => obsComposition w (fun l => if l = a then (1 + γ)⁻¹ else 0)))
            (fun a => wsp / obsBiomass w (fun l => if l = a then (1 + γ)⁻¹ else 0))
            (designQ Δ T (fun b => obsComposition w (((1 + γ * (T b).card)⁻¹ : ℝ) • ind (T b)))),
          ∃ θ₂ ∈ calibFiber (designQ Δ (fun a : Fin n => {a})
            (fun a => obsComposition w (fun l => if l = a then (1 + γ)⁻¹ else 0)))
            (fun a => wsp / obsBiomass w (fun l => if l = a then (1 + γ)⁻¹ else 0))
            (designQ Δ T (fun b => obsComposition w (((1 + γ * (T b).card)⁻¹ : ℝ) • ind (T b)))),
          fiberEntry Δ i j θ₁ < 0 ∧ 0 < fiberEntry Δ i j θ₂ := by
  have _dimension := hn
  let P := fun a : Fin n => obsComposition w (fun l => if l = a then (1 + γ)⁻¹ else 0)
  let Q := designQ Δ (fun a : Fin n => {a}) P
  let y := fun j : Fin n => wsp / obsBiomass w (fun l => if l = j then (1 + γ)⁻¹ else 0)
  let p := fun b => obsComposition w (((1 + γ * (T b).card)⁻¹ : ℝ) • ind (T b))
  let R := designQ Δ T p
  have hP (a : Fin n) : P a = Pi.single a 1 := singleton_composition w hw γ hγ a
  have hQ (c : Fin n → ℝ) (a : ℝ) (i : Fin n) :
      (Q *ᵥ theta c a) i = c i + Δ i i * a := singleton_action Δ P hP c a i
  change Q.rank = n ∧ ∀ i j : Fin n, i ≠ j → ∃ θ₁ ∈ calibFiber Q y R,
    ∃ θ₂ ∈ calibFiber Q y R, fiberEntry Δ i j θ₁ < 0 ∧ 0 < fiberEntry Δ i j θ₂
  constructor
  · refine Eq.trans (Matrix.mulVec_surjective_iff_rank_eq_card.mp ?_) (Fintype.card_fin n)
    intro z
    exact ⟨theta z 0, funext fun i => by simp [hQ]⟩
  let s := wsp * (1 + γ)
  have hs : 0 < s := by unfold s; positivity
  have hy (j : Fin n) : y j = s * (w j)⁻¹ := by
    simp [y, obsBiomass, mul_ite, s, div_eq_mul_inv, _root_.mul_inv_rev, mul_assoc]
  let a := s * κ
  let c := fun j => y j - a * Δ j j
  have heq (i j : Fin n) : gaugeB a Δ c i j = if i = j then y j else 0 := by
    change a * Δ i j + (y j - a * Δ j j) = _
    by_cases hij : i = j
    · simp [hij]
    · rw [ite_eq_right hij, hy]
      have h := congrArg (fun r : ℝ => s * r) (contrast_diff w γ κ Δ hΔ i j hij)
      dsimp [a]
      linarith only [h]
  have hzero : theta c a ∈ calibFiber Q y R := by
    refine ⟨?_, show 0 < s * κ from mul_pos hs hκ, ?_⟩
    · funext i
      rw [hQ]
      dsimp [c]
      ring
    · intro b
      rw [show R = designQ Δ T p from rfl, row_average Δ T p c a b (hT b)]
      have hc : (0 : ℝ) < (T b).card := by exact_mod_cast (hT b).card_pos
      refine mul_pos (inv_pos.mpr hc) (Finset.sum_pos ?_ (hT b))
      intro i hi
      have hz : (gaugeB a Δ c *ᵥ p b) i = y i * p b i := by
        simp [mulVec, dotProduct, heq, ite_mul]
      rw [hz, hy]
      exact mul_pos (mul_pos hs (inv_pos.mpr (hw i))) (observed_positive w hw γ hγ _ i hi)
  intro i j hij
  have hker : ∃ v, Q *ᵥ v = 0 ∧ fiberEntry Δ i j v ≠ 0 := by
    refine ⟨theta (fun l => -Δ l l) 1, ?_, ?_⟩
    · funext l
      simp [hQ]
    · change 1 * Δ i j + -Δ j j ≠ 0
      rw [one_mul, ← sub_eq_add_neg]
      intro h
      have hf := contrast_diff w γ κ Δ hΔ i j hij
      rw [h, mul_zero] at hf
      exact (neg_ne_zero.mpr (inv_pos.mpr (hw j)).ne') hf.symm
  apply (thm_3_2_2_sign_ambiguity_proof Q y R Δ i j hker).2.mpr
  exact ⟨_, hzero, (heq i j).trans (ite_eq_right hij)⟩

end
end SimplexGauge
