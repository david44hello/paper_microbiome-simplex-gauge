-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SimplexGauge.Defs.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Admissibility near the identity

The two-sided argument uses the finite family of solutions of the original
block equations, including signed solutions. This avoids perturbing inverses.
-/

open Matrix Filter Topology
open scoped Matrix

namespace SimplexGauge.Ray
public section
variable {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}

noncomputable def supp (x : Fin n → ℝ) := Finset.univ.filter fun i => x i ≠ 0

@[simp] theorem mem_supp {i : Fin n} : i ∈ supp x ↔ x i ≠ 0 := by
  simp [supp]

theorem nonempty_supp (hx : x ≠ 0) : (supp x).Nonempty := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact ⟨i, mem_supp.mpr hi⟩

theorem restrict_mulVec {S : Finset (Fin n)} (hs : supp x = S) (i : S) :
    (block B S *ᵥ fun j : S => x j) i = (B *ᵥ x) i := by
  calc
    _ = ∑ j ∈ S, B i j * x j := Finset.sum_attach S (fun j => B i j * x j)
    _ = _ := by
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
      have h : x j = 0 := by simpa [← hs] using hj
      rw [h, mul_zero]

theorem finite_solutions (P : Set (Fin n → ℝ))
    (hsol : ∀ x ∈ P, ∀ i, x i ≠ 0 → (B *ᵥ x) i = 1)
    (hdet : ∀ x ∈ P, x ≠ 0 → (block B (supp x)).det ≠ 0) : P.Finite := by
  refine Set.Finite.of_injOn (f := supp) (Set.mapsTo_univ _ _) ?_ Set.finite_univ
  intro x hx y hy he
  funext i
  by_cases hi : i ∈ supp x
  · have hx0 : x ≠ 0 := fun h => (mem_supp.mp hi) (congrFun h i)
    have hb : (fun j : supp x => x j) = (fun j : supp x => y j) := by
      apply Matrix.mulVec_injective_of_det_ne_zero (hdet x hx hx0)
      funext k
      rw [restrict_mulVec rfl, restrict_mulVec he.symm]
      rw [hsol x hx k (mem_supp.mp k.property),
        hsol y hy k (mem_supp.mp (he ▸ k.property : (k : Fin n) ∈ supp y))]
    exact congrFun hb ⟨i, hi⟩
  · have hi' : i ∉ supp y := by rwa [← he]
    simp only [mem_supp, not_not] at hi hi'
    exact hi.trans hi'.symm

theorem near_one (P : Set (Fin n → ℝ)) (hP : P.Finite) (k : Fin n → ℝ) :
    ∃ ε > (0 : ℝ), ∀ a ∈ Set.Ioo (1 - ε) (1 + ε), 0 < a ∧
      ∀ x ∈ P, 0 < a + ((1 - a) • k) ⬝ᵥ x := by
  have he : ∀ᶠ a : ℝ in 𝓝 1, 0 < a ∧ ∀ x ∈ P, 0 < a + ((1 - a) • k) ⬝ᵥ x := by
    refine (lt_mem_nhds zero_lt_one).and (hP.eventually_all.mpr ?_)
    intro x _
    simp only [smul_dotProduct, smul_eq_mul]
    have hc : Continuous fun a : ℝ => a + (1 - a) * (k ⬝ᵥ x) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simp))
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨ε, hε, fun a ha => h ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [ha.1, ha.2]

theorem on_support (hx : IsBEquilibrium B x) (i : Fin n) (hi : x i ≠ 0) :
    (B *ᵥ x) i = 1 := by
  have h := hx.2 i hi
  simp only [ones, Matrix.neg_mulVec, Pi.neg_apply] at h
  linarith

theorem right_interval (hdiag : ∀ i, 0 < B i i)
    (hdet : ∀ S : Finset (Fin n), S.Nonempty → Coexisting B S → (block B S).det ≠ 0) :
    ∃ ε > (0 : ℝ), Set.Ico 1 (1 + ε) ⊆ admSet B := by
  have hf : {x | IsBEquilibrium B x}.Finite := by
    refine finite_solutions _ (fun _ h => on_support h) ?_
    intro x hx hx0
    change IsBEquilibrium B x at hx
    apply hdet _ (nonempty_supp hx0)
    refine ⟨x, hx, fun i => ?_⟩
    rw [mem_supp]
    exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (hx.1 i) (Ne.symm h)⟩
  obtain ⟨ε, he, h⟩ := near_one _ hf (fun j => B j j)
  refine ⟨ε, he, ?_⟩
  intro a ha
  obtain ⟨ha0, hfor⟩ := h a ⟨by linarith [ha.1], ha.2⟩
  refine ⟨ha0, hfor, fun y hy => ?_⟩
  have hk : 0 ≤ (fun j => B j j) ⬝ᵥ y :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hdiag j).le (hy.1 j))
  rw [smul_dotProduct, smul_eq_mul]
  exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha.1) hk).trans_lt zero_lt_one)

theorem backward_pos {a : ℝ} {c y : Fin n → ℝ} (ha : 0 < a)
    (hdet : ∀ S : Finset (Fin n), S.Nonempty → (block B S).det ≠ 0)
    (hf : ∀ x : Fin n → ℝ, (∀ i, x i ≠ 0 → (B *ᵥ x) i = 1) → 0 < a + c ⬝ᵥ x)
    (hy : IsEquilibrium (gaugeR (ones n) (ones n)) (gaugeA a (ones n) (ones n) c (-B)) y) :
    0 < 1 - c ⬝ᵥ y := by
  have hr : gaugeR (ones n) (ones n) = ones n := by ext; simp [gaugeR, ones]
  have hA : gaugeA a (ones n) (ones n) c (-B) = -(a • B + vecMulVec 1 c) := by
    ext i j
    simp [gaugeA, ones]
    ring
  rw [hr, hA] at hy
  let b := 1 - c ⬝ᵥ y
  have hby (i : Fin n) (hi : y i ≠ 0) : a * (B *ᵥ y) i = b := by
    have h := on_support (B := a • B + vecMulVec 1 c) hy i hi
    simp only [add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one] at h
    exact eq_sub_of_add_eq h
  have hb : b ≠ 0 := by
    intro hz
    have hn : y ≠ 0 := by
      intro h
      simp [b, h] at hz
    have h0 : (fun j : supp y => y j) = 0 := by
      apply Matrix.eq_zero_of_mulVec_eq_zero (hdet _ (nonempty_supp hn))
      funext j
      rw [restrict_mulVec rfl]
      exact (mul_eq_zero.mp ((hby j (mem_supp.mp j.property)).trans hz)).resolve_left ha.ne'
    obtain ⟨j, hj⟩ := nonempty_supp hn
    exact (mem_supp.mp hj) (congrFun h0 ⟨j, hj⟩)
  have h := hf ((a / b) • y) (by
    intro i hi
    have hi' : y i ≠ 0 := by
      intro h
      simp [h] at hi
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, hby i hi', div_self hb])
  rw [dotProduct_smul, smul_eq_mul] at h
  have he : a + a / b * (c ⬝ᵥ y) = a / b := by
    field_simp
    dsimp [b]
    ring
  rw [he] at h
  exact (div_pos_iff_of_pos_left ha).mp h

/-- Nonsingularity on all nonempty principal blocks suffices. The signed
solutions need not have all coordinates nonzero. -/
theorem open_interval
    (hdet : ∀ S : Finset (Fin n), S.Nonempty → (block B S).det ≠ 0) :
    ∃ ε > (0 : ℝ), Set.Ioo (1 - ε) (1 + ε) ⊆ admSet B := by
  let P := {x : Fin n → ℝ | ∀ i, x i ≠ 0 → (B *ᵥ x) i = 1}
  have hf : P.Finite :=
    finite_solutions (B := B) P (fun _ hx => hx) (fun _ _ hx => hdet _ (nonempty_supp hx))
  obtain ⟨ε, he, h⟩ := near_one _ hf (fun j => B j j)
  refine ⟨ε, he, ?_⟩
  intro a ha
  obtain ⟨ha0, hfor⟩ := h a ha
  exact ⟨ha0, fun x hx => hfor x (on_support hx), fun _ hy => backward_pos ha0 hdet hfor hy⟩

end
end SimplexGauge.Ray

namespace SimplexGauge
public section
variable {n : ℕ}

theorem thm_3_1_1_right_proof (B : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ i, 0 < B i i)
    (hB : ¬ IsGauge B) (hnonsing : ∀ S, Coexisting B S → IsUnit (block B S).det) :
    ∃ ε > 0, Set.Ico 1 (1 + ε) ⊆ admSet B := by
  have _nongauge := hB
  exact Ray.right_interval hdiag fun S _ hS => (hnonsing S hS).ne_zero

theorem thm_3_1_1_two_sided_proof (B : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ i, 0 < B i i)
    (hB : ¬ IsGauge B)
    (hnondeg : ∀ S : Finset (Fin n), S.Nonempty →
      IsUnit (block B S).det ∧ ∀ i, ((block B S)⁻¹ *ᵥ fun _ => (1 : ℝ)) i ≠ 0) :
    ∃ ε > 0, Set.Ioo (1 - ε) (1 + ε) ⊆ admSet B := by
  have _nongauge := hB
  have _positive := hdiag
  exact Ray.open_interval fun S hS => (hnondeg S hS).1.ne_zero

end
end SimplexGauge
