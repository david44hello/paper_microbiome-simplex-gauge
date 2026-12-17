-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SimplexGauge.Defs.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Matrix
open scoped Matrix

namespace SimplexGauge.PositiveBlock
public section

variable {ι : Type*} [Fintype ι] [Nontrivial ι]

/-- Test a positive quadratic form on the coordinate vectors after projecting
along the positive solution onto the hyperplane orthogonal to the weights. -/
theorem trace_gt_level (B : Matrix ι ι ℝ) (x d : ι → ℝ) (h : ℝ)
    (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hBx : B *ᵥ x = h • (1 : ι → ℝ))
    (hb : ∀ v : ι → ℝ, v ≠ 0 → 0 < ∑ i, d i * v i * (B *ᵥ v) i) :
    h < ∑ i, B i i * x i := by
  classical
  let T : ℝ := (d * x) ⬝ᵥ 1
  have hT : 0 < T := by
    rw [show T = ∑ i, d i * x i from dotProduct_one (d * x)]
    exact Finset.sum_pos (fun i _ => mul_pos (hd i) (hx i)) Finset.univ_nonempty
  have hcol (j : ι) : ((d * x) ᵥ* B) j < T * B j j := by
    let e : ι → ℝ := Pi.single j 1
    let v := T • e - d j • x
    have hv : v ≠ 0 := by
      obtain ⟨k, hk⟩ := exists_ne j
      intro hv
      have hh := congrFun hv k
      simp [v, e, hk, (hd j).ne', (hx k).ne'] at hh
    have hm : d * v = d j • (T • e - d * x) := by
      funext i
      by_cases hij : i = j
      · subst i
        simp [v, e, mul_sub]
      · simp [v, e, hij]
        ring
    have hp : 0 < (d * v) ⬝ᵥ (B *ᵥ v) := hb v hv
    rw [hm, smul_dotProduct, smul_eq_mul] at hp
    have hzero : (T • e - d * x) ⬝ᵥ 1 = 0 := by
      rw [sub_dotProduct, smul_dotProduct, single_one_dotProduct]
      simp [T]
    have hres := pos_of_mul_pos_right hp (hd j).le
    rw [show v = T • e - d j • x from rfl, mulVec_sub, mulVec_smul, mulVec_smul, hBx,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_smul, hzero, smul_zero,
      smul_zero, sub_zero, smul_eq_mul] at hres
    have hn := pos_of_mul_pos_right hres hT.le
    rw [sub_dotProduct, smul_dotProduct, single_one_dotProduct, dotProduct_mulVec,
      dotProduct_single_one, mulVec_single_one, smul_eq_mul] at hn
    exact sub_pos.mp hn
  have hs := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun j _ => mul_lt_mul_of_pos_right (hcol j) (hx j))
  change ((d * x) ᵥ* B) ⬝ᵥ x < ∑ j, T * B j j * x j at hs
  rw [← dotProduct_mulVec, hBx, dotProduct_smul, smul_eq_mul, mul_comm h] at hs
  simp_rw [mul_assoc T, ← Finset.mul_sum] at hs
  exact lt_of_mul_lt_mul_left hs hT.le

/-- Any positive solution on at least two indices forces a positive gauge
scale under diagonal stability of the two blocks, irrespective of parity. -/
theorem sign_of_shared_block (B : Matrix ι ι ℝ) (a : ℝ) (x c d e : ι → ℝ)
    (hx : ∀ i, 0 < x i) (hBx : B *ᵥ x = 1) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hb : ∀ v : ι → ℝ, v ≠ 0 → 0 < ∑ i, d i * v i * (B *ᵥ v) i)
    (ht : ∀ v : ι → ℝ, v ≠ 0 →
      0 < ∑ i, e i * v i * ((a • B + vecMulVec 1 c) *ᵥ v) i) :
    0 < a := by
  have hs := trace_gt_level B x d 1 hd hx (by simpa using hBx) hb
  have htx : (a • B + vecMulVec 1 c) *ᵥ x = (a + c ⬝ᵥ x) • (1 : ι → ℝ) := by
    rw [add_mulVec, smul_mulVec, hBx, vecMulVec_mulVec, op_smul_eq_smul, add_smul]
  have hs' := trace_gt_level _ x e _ he hx htx ht
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
    Pi.one_apply, one_mul, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at hs'
  change a + c ⬝ᵥ x < a * (∑ i, B i i * x i) + c ⬝ᵥ x at hs'
  have hmul := lt_of_add_lt_add_right hs'
  exact pos_of_mul_pos_left (by rw [mul_sub, mul_one]; exact sub_pos.mpr hmul) (sub_pos.mpr hs).le


end
end SimplexGauge.PositiveBlock

namespace SimplexGauge
public section
variable {n : ℕ}

theorem weighted_form {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} {d : ι → ℝ}
    (hp : (diagonal d * B + Bᵀ * diagonal d).PosDef)
    (v : ι → ℝ) (hv : v ≠ 0) :
    0 < ∑ i, d i * v i * (B *ᵥ v) i := by
  have h := hp.dotProduct_mulVec_pos hv
  rw [star_trivial, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_transpose_mulVec] at h
  have he : v ⬝ᵥ (diagonal d *ᵥ (B *ᵥ v)) = (diagonal d *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mulVec_diagonal, mulVec_diagonal]
    ring
  rw [he] at h
  have hw : 0 < (diagonal d *ᵥ v) ⬝ᵥ (B *ᵥ v) := by linarith
  simpa only [dotProduct, mulVec_diagonal] using hw

theorem stable_block {B : Matrix (Fin n) (Fin n) ℝ}
    (h : VGStable B) (S : Finset (Fin n)) :
    ∃ d : S → ℝ, (∀ i, 0 < d i) ∧
      ∀ v : S → ℝ, v ≠ 0 → 0 < ∑ i, d i * v i * (block B S *ᵥ v) i := by
  obtain ⟨d, hd, hp⟩ := h
  let e : S → ℝ := fun i => d i
  refine ⟨e, fun i => hd i, weighted_form ?_⟩
  have hs := hp.submatrix (show Function.Injective (fun i : S => i.val) from Subtype.val_injective)
  convert hs using 1
  ext i j
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, e, block]

theorem stable_scale {B : Matrix (Fin n) (Fin n) ℝ} {a : ℝ} {c : Fin n → ℝ}
    (hb : VGStable B) (ht : VGStable (gaugeB a B c))
    {S : Finset (Fin n)} (hn : 2 ≤ S.card) (hS : Coexisting B S) : 0 < a := by
  have hc : 1 < Fintype.card S := by rw [Fintype.card_coe]; exact hn
  let : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨x, hx, hs⟩ := hS
  obtain ⟨d, hd, hp⟩ := stable_block hb S
  obtain ⟨e, he, hq⟩ := stable_block ht S
  have hpos (i : S) := (hs i).mpr i.property
  have hB : block B S *ᵥ (fun i : S => x i) = 1 := by
    funext i
    have h := hx.2 i (hpos i).ne'
    simp only [ones, neg_mulVec, Pi.neg_apply] at h
    have heq : (B *ᵥ x) i = 1 := by linarith
    change (∑ j : S, B i j * x j) = 1
    rw [← heq]
    have hx0 (j : Fin n) (hj : j ∉ S) : x j = 0 :=
      le_antisymm (le_of_not_gt fun h => hj ((hs j).mp h)) (hx.1 j)
    calc
      _ = ∑ j ∈ S, B i j * x j := Finset.sum_attach S (fun j => B i j * x j)
      _ = _ := Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by rw [hx0 j hj, mul_zero]
  have hg : block (gaugeB a B c) S =
      a • block B S + vecMulVec 1 (fun j : S => c j) := by
    ext i j
    simp [block, gaugeB]
  rw [hg] at hq
  exact PositiveBlock.sign_of_shared_block _ a _ _ d e hpos hB hd he hp hq

end
end SimplexGauge

namespace SimplexGauge
public section
variable {n : ℕ}

theorem thm_2_3_2b_even_proof (B : Matrix (Fin n) (Fin n) ℝ) (F : Finset (Finset (Fin n)))
    (p : Finset (Fin n) → Fin n → ℝ) (hp : IsCompositionFamily F p) (N : Finset (Fin n) → ℝ)
    (hN : RealizesWith B F p N) (α : ℝ) (c : Fin n → ℝ) (hstB : VGStable B)
    (hstBt : VGStable (gaugeB α B c)) (S : Finset (Fin n)) (hS : S ∈ F) (heven : Even S.card) :
    0 < α := by
  obtain ⟨hp0, hps, hsum⟩ := hp S hS
  obtain ⟨hpos, hreal⟩ := hN S hS
  have hn : S.Nonempty := by
    by_contra h
    have hpz (i : Fin n) : p S i = 0 := by
      by_contra hi
      exact h ⟨i, (hps i).mp hi⟩
    simp [hpz] at hsum
  have hcard : 2 ≤ S.card := by
    obtain ⟨k, hk⟩ := heven
    have := hn.card_pos
    omega
  refine stable_scale hstB hstBt hcard ⟨N S • p S, ⟨fun i => ?_, fun i hi => ?_⟩, fun i => ?_⟩
  · exact mul_nonneg hpos.le (hp0 i)
  · have hi' : p S i ≠ 0 := fun h => hi (by simp [h])
    rw [neg_mulVec, mulVec_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      hreal i ((hps i).mp hi'), mul_inv_cancel₀ hpos.ne']
    simp [ones]
  · rw [Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hpos, ← hps i]
    exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (hp0 i) (Ne.symm h)⟩

end
end SimplexGauge
