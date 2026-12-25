-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SimplexGauge.Defs.Basic
import SimplexGauge.Proofs.Monoculture
import SimplexGauge.Proofs.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Matrix
open scoped Matrix

namespace SimplexGauge
public section

/-- **Theorem 3.1, singleton admissible set.** For `B` with rows `(1, -3, 2)`, `(-1, 1, 0)`,
`(0, -1, 1)` (Theorem 3.1, after the proof), `B` has positive diagonal, `B ∉ 𝒢`, and `I_adm(B) = {1}`. -/
theorem thm_3_1_singleton_example_proof :
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![1, -3, 2; -1, 1, 0; 0, -1, 1]
    (∀ i, 0 < B i i) ∧ ¬ IsGauge B ∧ admSet B = {1} := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := !![1, -3, 2; -1, 1, 0; 0, -1, 1]
  change (∀ i, 0 < B i i) ∧ ¬ IsGauge B ∧ admSet B = {1}
  have hdiag (i : Fin 3) : B i i = 1 := by
    fin_cases i <;> norm_num [B]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [hdiag i]
    norm_num
  · rintro ⟨c, hc⟩
    have hh : B 0 0 = B 1 0 := (hc 0 0).trans (hc 1 0).symm
    norm_num [B] at hh
  · ext α
    simp only [Set.mem_singleton_iff]
    constructor
    · intro ha
      change 0 < α ∧
        TwoSidedAdmissible (ones 3) (-B) α (ones 3)
          ((1 - α) • fun j => B j j) at ha
      rcases ha with ⟨hαpos, hf, hb⟩
      rcases lt_trichotomy α 1 with hlt | heq | hgt
      · exfalso
        have hd : 0 < 3 * (1 - α) := by linarith
        let q : ℝ := (3 * (1 - α))⁻¹
        have hqpos : 0 < q := by
          exact inv_pos.mpr hd
        have hq : (3 * (1 - α)) * q = 1 := by
          exact mul_inv_cancel₀ (ne_of_gt hd)
        let y : Fin 3 → ℝ := fun _ => q
        have hy :
            IsEquilibrium (gaugeR (ones 3) (ones 3))
              (gaugeA α (ones 3) (ones 3)
                ((1 - α) • fun j => B j j) (-B)) y := by
          constructor
          · intro i
            exact hqpos.le
          · intro i hi
            fin_cases i <;>
              norm_num [gaugeR, gaugeA, ones, B, y, Matrix.mulVec,
                dotProduct, Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul] <;>
              nlinarith only [hq]
        have hbad := hb y hy
        norm_num [dotProduct, Fin.sum_univ_succ, B, y,
          Pi.smul_apply, smul_eq_mul] at hbad
        nlinarith only [hq, hbad]
      · exact heq
      · exfalso
        have hd : 0 < α - 1 := sub_pos.mpr hgt
        let t : ℝ := (α - 1)⁻¹
        have ht : 0 < t := by
          exact inv_pos.mpr hd
        have htprod : (α - 1) * t = 1 := by
          exact mul_inv_cancel₀ (ne_of_gt hd)
        let x : Fin 3 → ℝ := ![1 + t, 2 + t, 3 + t]
        have hx : IsEquilibrium (ones 3) (-B) x := by
          constructor
          · intro i
            fin_cases i <;> dsimp [x] <;> linarith
          · intro i hi
            fin_cases i <;>
              norm_num [ones, B, x, Matrix.mulVec, dotProduct,
                Fin.sum_univ_succ] <;> ring
        have hbad := hf x hx
        norm_num [dotProduct, Fin.sum_univ_succ, B, x,
          Pi.smul_apply, smul_eq_mul] at hbad
        nlinarith only [hbad, htprod, hgt]
    · intro hα
      subst α
      simp [admSet, TwoSidedAdmissible, dotProduct]

/-- **Theorem 4.3, last sentence: box cap is not invariant under arbitrary bias rescalings.**
Up to positive scaling, the unboxed cone `𝒞_cmd` is invariant under every positive rescaling
`Δ ↦ Δ W⁻¹`, whereas for every `n ≥ 2` and every fixed box cap `M ≥ 1`, there exist `Δ ∈ 𝒞_cmd`
with `|Δ_ab| ≤ M` and positive `w` such that no `s > 0` brings `s Δ W⁻¹` back into `𝒞_cmd` under
the box cap `M` (Theorem 4.3, last sentence). -/
theorem thm_4_3_box_not_invariant_proof :
    (∀ {n : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ),
      InGaugePerp Δ → (∀ i, 1 ≤ Δ i i) → (∀ i, 0 < w i) →
      ∃ s : ℝ, 0 < s ∧ InGaugePerp (s • biasMatrix Δ w) ∧
        ∀ i, 1 ≤ (s • biasMatrix Δ w) i i) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ M : ℝ, 1 ≤ M →
      ∃ (Δ : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ),
        InGaugePerp Δ ∧ (∀ i, 1 ≤ Δ i i) ∧ (∀ a b, |Δ a b| ≤ M) ∧ (∀ i, 0 < w i) ∧
        ¬ ∃ s : ℝ, 0 < s ∧ InGaugePerp (s • biasMatrix Δ w) ∧
          (∀ i, 1 ≤ (s • biasMatrix Δ w) i i) ∧
          (∀ a b, |(s • biasMatrix Δ w) a b| ≤ M)) := by
  classical
  constructor
  · intro n Δ w hΔ hd hw
    let s : ℝ := 1 + ∑ j, w j
    have hsum : 0 ≤ ∑ j, w j :=
      Finset.sum_nonneg fun j _ => (hw j).le
    have hs : 0 < s := by
      dsimp only [s]
      linarith
    refine ⟨s, hs, ?_, ?_⟩
    · intro j
      change (∑ i, s * (Δ i j / w j)) = 0
      calc
        (∑ i, s * (Δ i j / w j)) =
            (s / w j) * ∑ i, Δ i j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = 0 := by rw [hΔ j, mul_zero]
    · intro i
      have hwi : w i ≤ ∑ j, w j :=
        Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ i)
      have hws : w i ≤ s := by
        dsimp only [s]
        linarith
      have hsd : w i ≤ s * Δ i i := by
        calc
          w i ≤ s := hws
          _ = s * 1 := (mul_one s).symm
          _ ≤ s * Δ i i := mul_le_mul_of_nonneg_left (hd i) hs.le
      change 1 ≤ s * (Δ i i / w i)
      rw [← mul_div_assoc]
      exact (le_div_iff₀ (hw i)).2 (by simpa using hsd)
  · intro n hn M hM
    let z : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hn⟩
    let o : Fin n := ⟨1, lt_of_lt_of_le (by decide : 1 < 2) hn⟩
    have hzo : z ≠ o := by
      intro h
      have hval : (0 : ℕ) = 1 := congrArg Fin.val h
      norm_num at hval
    let f : Fin n → Fin n := fun j => if j = z then o else z
    have hf (j : Fin n) : j ≠ f j := by
      by_cases hj : j = z
      · subst j
        simpa [f] using hzo
      · simpa [f, hj] using hj
    -- Each column has a 1 on the diagonal and a -1 at a different row.
    let Δ : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j =>
        (if i = j then 1 else 0) - (if i = f j then 1 else 0)
    have hperp : InGaugePerp Δ := by
      intro j
      change (∑ i : Fin n,
        ((if i = j then (1 : ℝ) else 0) -
          (if i = f j then 1 else 0))) = 0
      simp [Finset.sum_sub_distrib]
    have hdiag (i : Fin n) : Δ i i = 1 := by
      simp [Δ, hf i]
    have hbound (a b : Fin n) : |Δ a b| ≤ M := by
      have hab : |Δ a b| ≤ (1 : ℝ) := by
        change |(if a = b then (1 : ℝ) else 0) -
          (if a = f b then 1 else 0)| ≤ 1
        split_ifs <;> norm_num
      exact hab.trans hM
    let w : Fin n → ℝ := fun j => if j = o then M + 1 else 1
    have hw (i : Fin n) : 0 < w i := by
      dsimp only [w]
      split_ifs <;> linarith
    refine ⟨Δ, w, hperp, ?_, hbound, hw, ?_⟩
    · intro i
      simp [hdiag i]
    · rintro ⟨s, hs, hsp, hsd, hsb⟩
      have hwo : w o = M + 1 := by simp [w]
      have hwz : w z = 1 := by simp [w, hzo]
      have ho := hsd o
      change 1 ≤ s * (Δ o o / w o) at ho
      rw [hdiag o, hwo] at ho
      have hmpos : 0 < M + 1 := by linarith
      have hratio : 1 ≤ s / (M + 1) := by
        simpa only [one_div, div_eq_mul_inv, one_mul] using ho
      have hlow : M + 1 ≤ s := by
        have hh := (le_div_iff₀ hmpos).mp hratio
        simpa only [one_mul] using hh
      have hz := hsb z z
      change |s * (Δ z z / w z)| ≤ M at hz
      rw [hdiag z, hwz, div_one, mul_one] at hz
      have hhigh : s ≤ M := (le_abs_self s).trans hz
      linarith

end
end SimplexGauge
