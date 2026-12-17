-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SimplexGauge.Defs.Basic
import SimplexGauge.Proofs.SingletonDesign
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Matrix Filter
open scoped Matrix

namespace SimplexGauge
public section
namespace BiasLimit

/-- Subtracting two thirds of the third column cancels the row
supported solely on index two. Every other row has total weight at least L. -/
noncomputable def shift : Fin 3 → ℝ := fun j => if j = 2 then -(2 / 3) else 0

noncomputable def contrast (L : ℝ) := projPerp (biasMatrix 1 ![L, L, 1])

theorem weights_pos {L : ℝ} (hL : 0 < L) (j : Fin 3) :
    0 < (![L, L, 1] : Fin 3 → ℝ) j := by
  fin_cases j <;> simp [hL]

theorem scaled_entry {L : ℝ} (hL : 0 < L) (i j : Fin 3) :
    gaugeB 1 (contrast L) shift i j * (![L, L, 1] : Fin 3 → ℝ) j =
      (if j = i then (1 : ℝ) else 0) - 1 / 3 - (if j = 2 then 2 / 3 else 0) := by
  have h := weights_pos hL j
  have hcol : ∑ k, biasMatrix 1 ![L, L, 1] k j = 1 / (![L, L, 1] : Fin 3 → ℝ) j := by
    simp [biasMatrix, Matrix.one_apply, ite_div]
  have hshift : shift j * (![L, L, 1] : Fin 3 → ℝ) j = -(if j = 2 then 2 / 3 else 0) := by
    by_cases hj : j = 2 <;> simp [shift, hj]
  simp only [gaugeB, Matrix.of_apply, one_mul, contrast, projPerp, hcol, add_mul, hshift]
  simp only [biasMatrix, Matrix.of_apply, Matrix.one_apply, eq_comm (a := i)]
  norm_num
  field_simp
  ring

theorem row_value {L : ℝ} (hL : 0 < L) (S : Finset (Fin 3)) (i : Fin 3) (hi : i ∈ S) :
    (gaugeB 1 (contrast L) shift *ᵥ obsComposition ![L, L, 1] (ind S)) i =
      (obsBiomass ![L, L, 1] (ind S))⁻¹ *
        (1 - (S.card : ℝ) / 3 - (2 / 3) * ind S 2) := by
  let w : Fin 3 → ℝ := ![L, L, 1]
  have hind : ∑ j, ind S j = (S.card : ℝ) := by simp [ind]
  rw [obsComposition, composition, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  change (∑ j, gaugeB 1 (contrast L) shift i j * (w j * ind S j)) = _
  simp_rw [← mul_assoc, show ∀ j, gaugeB 1 (contrast L) shift i j * w j =
    (if j = i then (1 : ℝ) else 0) - 1 / 3 - (if j = 2 then 2 / 3 else 0) from
      scaled_entry hL i, sub_mul, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, hind]
  simp [ind, hi]
  ring

theorem row_bound {L : ℝ} (hL : 0 < L) (S : Finset (Fin 3)) {i : Fin 3} (hi : i ∈ S) :
    |(gaugeB 1 (contrast L) shift *ᵥ obsComposition ![L, L, 1] (ind S)) i| ≤ L⁻¹ := by
  rw [row_value hL S i hi]
  by_cases hs : S = {2}
  · subst S
    norm_num [ind]
    positivity
  have hex : ∃ j ∈ S, j ≠ 2 := by
    by_contra! h
    exact hs (Finset.eq_singleton_iff_unique_mem.mpr ⟨h i hi ▸ hi, h⟩)
  obtain ⟨j, hj, hj2⟩ := hex
  have hw : (![L, L, 1] : Fin 3 → ℝ) j = L := by
    fin_cases j <;> simp_all
  have hN : L ≤ obsBiomass ![L, L, 1] (ind S) := by
    have hsum := Finset.single_le_sum
      (f := fun k => (![L, L, 1] : Fin 3 → ℝ) k * ind S k)
      (fun k _ => mul_nonneg (weights_pos hL k).le (by unfold ind; split <;> simp))
      (Finset.mem_univ j)
    rw [hw, show ind S j = 1 by simp [ind, hj], mul_one] at hsum
    exact hsum
  have hnum : |1 - (S.card : ℝ) / 3 - (2 / 3) * ind S 2| ≤ 1 := by
    have hcard : (S.card : ℝ) ≤ 3 := by
      exact_mod_cast (show S.card ≤ 3 by simpa using S.card_le_univ)
    have hcard0 : (0 : ℝ) ≤ S.card := by positivity
    rw [abs_le]
    unfold ind
    split <;> constructor <;> linarith
  rw [abs_mul, abs_of_pos (inv_pos.mpr (hL.trans_le hN))]
  exact (mul_le_of_le_one_right (inv_pos.mpr (hL.trans_le hN)).le hnum).trans
    (by simpa using one_div_le_one_div_of_le hL hN)


variable {m : ℕ} (S : Fin m → Finset (Fin 3))

noncomputable def design (L : ℝ) :=
  designQ (contrast L) S (fun b => obsComposition ![L, L, 1] (ind (S b)))

theorem design_bound (hS : ∀ b, (S b).Nonempty) {L : ℝ} (hL : 0 < L) (b : Fin m) :
    |(design S L *ᵥ theta shift 1) b| ≤ L⁻¹ := by
  have hc : (0 : ℝ) < (S b).card := by exact_mod_cast (hS b).card_pos
  rw [design, Calibration.row_average _ _ _ _ _ _ (hS b), abs_mul,
    abs_of_pos (inv_pos.mpr hc)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hc).le).trans ?_
  have hb := Finset.sum_le_sum (fun i (hi : i ∈ S b) => row_bound hL (S b) hi)
  refine (mul_le_mul_of_nonneg_left hb (inv_pos.mpr hc).le).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

theorem norm_bound (hS : ∀ b, (S b).Nonempty) {L : ℝ} (hL : 0 < L) :
    l2norm (design S L *ᵥ theta shift 1) ≤ Real.sqrt m / L := by
  have hsq : ∑ b, ((design S L *ᵥ theta shift 1) b) ^ 2 ≤ m * (L⁻¹) ^ 2 := by
    have h (b : Fin m) : ((design S L *ᵥ theta shift 1) b) ^ 2 ≤ (L⁻¹) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (design_bound S hS hL b) 2
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun b _ => h b)
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_pos.mpr hL).le] at h
  simpa only [l2norm, dotProduct, sq, div_eq_mul_inv] using h

theorem estimate (hS : ∀ b, (S b).Nonempty) {L : ℝ} (hL : 0 < L) :
    0 ≤ smin (design S L) ∧ smin (design S L) ≤ Real.sqrt m / L := by
  have hne : theta shift 1 ≠ 0 := by
    intro h
    have he := congrFun h (Sum.inr ())
    exact one_ne_zero he
  let v : {v : Fin 3 ⊕ Unit → ℝ // v ≠ 0} := ⟨theta shift 1, hne⟩
  let : Nonempty {v : Fin 3 ⊕ Unit → ℝ // v ≠ 0} := ⟨v⟩
  have ht : 1 ≤ l2norm (theta shift 1) := by
    have h : (1 : ℝ) ≤ (theta shift 1) ⬝ᵥ (theta shift 1) := by
      have hsingle := Finset.single_le_sum (f := fun i => theta shift 1 i * theta shift 1 i)
        (fun i _ => mul_self_nonneg _) (Finset.mem_univ (Sum.inr ()))
      simpa only [theta, Sum.elim_inr, one_mul, dotProduct] using hsingle
    simpa [l2norm] using Real.sqrt_le_sqrt h
  have ht' := lt_of_lt_of_le zero_lt_one ht
  constructor
  · exact le_ciInf fun _ => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · refine le_trans (b := l2norm (design S L *ᵥ theta shift 1) / l2norm (theta shift 1)) ?_ ?_
    · apply ciInf_le _ v
      refine ⟨0, ?_⟩
      rintro _ ⟨w, rfl⟩
      exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · exact (div_le_iff₀ ht').mpr ((norm_bound S hS hL).trans
        (le_mul_of_one_le_right (by positivity) ht))

end BiasLimit

theorem cor_3_4_bias_collapse_proof {m : ℕ} (S : Fin m → Finset (Fin 3)) (hS : ∀ b, (S b).Nonempty) :
    Filter.Tendsto
      (fun L : ℝ => smin (designQ (projPerp (biasMatrix 1 ![L, L, 1])) S
        (fun b => obsComposition ![L, L, 1] (ind (S b)))))
      Filter.atTop (nhds 0) := by
  have hu : Filter.Tendsto (fun L : ℝ => Real.sqrt m / L) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    ((eventually_gt_atTop 0).mono fun _ hL => (BiasLimit.estimate S hS hL).1)
    ((eventually_gt_atTop 0).mono fun _ hL => (BiasLimit.estimate S hS hL).2)

end
end SimplexGauge
