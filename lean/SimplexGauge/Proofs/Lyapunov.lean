-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SimplexGauge.Defs.Basic
import SimplexGauge.Proofs.Trace
import SimplexGauge.Proofs.Interval
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Stability on the open face

The weighted quadratic dissipation precludes remaining outside a fixed
ball forever. A positive minimum of the Lyapunov function on a small
sphere prevents a trajectory starting sufficiently near equilibrium
from crossing that sphere. No compactness of the full orbit is needed.
-/

open Matrix Filter Topology
open scoped Matrix

namespace SimplexGauge
public section
variable {n : ℕ}
namespace Lyapunov

noncomputable def loss (x u : ℝ) : ℝ := u - x - x * Real.log (u / x)

theorem loss_nonneg {x u : ℝ} (hx : 0 < x) (hu : 0 < u) : 0 ≤ loss x u := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu hx)) hx.le
  rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] at h
  exact sub_nonneg.mpr h

theorem loss_pos {x u : ℝ} (hx : 0 < x) (hu : 0 < u) (hne : u ≠ x) : 0 < loss x u := by
  have h := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hu hx)
    (fun h => hne ((div_eq_one_iff_eq hx.ne').mp h))) hx
  rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] at h
  exact sub_pos.mpr h

noncomputable def energy (S : Finset (Fin n)) (d r x u : Fin n → ℝ) : ℝ :=
  ∑ i ∈ S, (d i / r i) * loss (x i) (u i)

noncomputable def dissipation (B : Matrix (Fin n) (Fin n) ℝ) (d v : Fin n → ℝ) : ℝ :=
  ∑ i, d i * v i * (B *ᵥ v) i

variable {S : Finset (Fin n)} {d r x u : Fin n → ℝ} {B : Matrix (Fin n) (Fin n) ℝ}

theorem energy_self (S : Finset (Fin n)) (d r x : Fin n → ℝ) :
    energy S d r x x = 0 := by
  simp [energy, loss]

theorem energy_nonneg (hd : ∀ i, 0 < d i) (hr : ∀ i, 0 < r i)
    (hx : ∀ i ∈ S, 0 < x i) (hu : ∀ i ∈ S, 0 < u i) : 0 ≤ energy S d r x u :=
  Finset.sum_nonneg fun i hi => mul_nonneg (div_pos (hd i) (hr i)).le
    (loss_nonneg (hx i hi) (hu i hi))

theorem energy_pos (hd : ∀ i, 0 < d i) (hr : ∀ i, 0 < r i)
    (hx : ∀ i ∈ S, 0 < x i) (hu : ∀ i ∈ S, 0 < u i)
    (hout : ∀ i ∉ S, u i = x i) (hne : u ≠ x) : 0 < energy S d r x u := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hmem : j ∈ S := by_contra fun h => hj (hout j h)
  exact Finset.sum_pos' (fun i hi => mul_nonneg (div_pos (hd i) (hr i)).le
      (loss_nonneg (hx i hi) (hu i hi)))
    ⟨j, hmem, mul_pos (div_pos (hd j) (hr j)) (loss_pos (hx j hmem) (hu j hmem) hj)⟩

theorem energy_continuous (d r : Fin n → ℝ)
    (hx : ∀ i ∈ S, 0 < x i) (hu : ∀ i ∈ S, 0 < u i) :
    ContinuousAt (energy S d r x) u := by
  unfold ContinuousAt energy
  refine tendsto_finsetSum (f := fun i (z : Fin n → ℝ) => d i / r i * loss (x i) (z i)) S
    fun i hi => ?_
  unfold loss
  have hcoord : ContinuousAt (fun z : Fin n → ℝ => z i) u := (continuous_apply i).continuousAt
  have hlog := (hcoord.div_const (x i)).log (div_pos (hu i hi) (hx i hi)).ne'
  exact continuousAt_const.mul
    ((hcoord.sub continuousAt_const).sub (continuousAt_const.mul hlog))

theorem coordinate_deriv {f : ℝ → ℝ} {t x r d b : ℝ}
    (hr : 0 < r) (hx : 0 < x) (hf : 0 < f t)
    (hd : HasDerivAt f (r * f t * (1 - b)) t) :
    HasDerivAt (fun s => d / r * loss x (f s)) (d * (f t - x) * (1 - b)) t := by
  have hlog := (hd.div_const x).log (div_pos hf hx).ne'
  convert ((hd.sub_const x).sub (hlog.const_mul x)).const_mul (d / r) using 1
  · rfl
  · field_simp

theorem energy_deriv {y : ℝ → Fin n → ℝ} {t : ℝ}
    (d : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hx : IsBEquilibrium B x)
    (hxS : ∀ i, 0 < x i ↔ i ∈ S)
    (hy : ∀ i, 0 < y t i ↔ i ∈ S) (hout : ∀ i ∉ S, y t i = 0)
    (hsol : ∀ i ∈ S, HasDerivAt (fun s => y s i) (r i * y t i * (1 - (B *ᵥ y t) i)) t) :
    HasDerivAt (fun s => energy S d r x (y s)) (-dissipation B d (y t - x)) t := by
  have hval : -dissipation B d (y t - x) =
      ∑ i ∈ S, d i * (y t i - x i) * (1 - (B *ᵥ y t) i) := by
    unfold dissipation
    rw [← Finset.sum_neg_distrib]
    symm
    calc
      _ = ∑ i ∈ S, -(d i * (y t - x) i * (B *ᵥ (y t - x)) i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [mulVec_sub, Pi.sub_apply, Pi.sub_apply,
          Ray.on_support hx i ((hxS i).mpr hi).ne']
        ring
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hi0 := le_antisymm (le_of_not_gt (fun h => hi ((hxS i).mp h))) (hx.1 i)
        simp [hout i hi, hi0]
  rw [hval]
  exact HasDerivAt.fun_sum (A := fun i s => d i / r i * loss (x i) (y s i))
    (fun i hi => coordinate_deriv (hr i) ((hxS i).mpr hi) ((hy i).mpr hi) (hsol i hi))

/-- Strict positivity of the quadratic form is uniform on the unit sphere. -/
theorem coercive (h : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dissipation B d v) :
    ∃ c > (0 : ℝ), ∀ v : Fin n → ℝ, c * ‖v‖ ^ 2 ≤ dissipation B d v := by
  have hc : Continuous (dissipation B d) := by
    unfold dissipation Matrix.mulVec dotProduct
    fun_prop
  have hu : ∀ v ∈ Metric.sphere (0 : Fin n → ℝ) 1, 0 < dissipation B d v := by
    intro v hv
    exact h v (by rintro rfl; simp at hv)
  obtain ⟨c, hpos, hlow⟩ :=
    (isCompact_sphere (0 : Fin n → ℝ) 1).exists_forall_le' hc.continuousOn hu
  refine ⟨c, hpos, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv, dissipation]
  have hn := norm_pos_iff.mpr hv
  have hunit : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  refine (mul_le_mul_of_nonneg_right (hlow _ hunit) (sq_nonneg _)).trans_eq ?_
  unfold dissipation
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

/-- Within a small sphere about the equilibrium all active coordinates
are positive. On its intersection with the supporting subspace, the
energy has a uniform strictly positive lower bound. -/
theorem barrier (hd : ∀ i, 0 < d i) (hr : ∀ i, 0 < r i) (hx : ∀ i ∈ S, 0 < x i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < ε ∧ ∃ b > (0 : ℝ), ∀ z : Fin n → ℝ,
      dist z x = ρ → (∀ i ∉ S, z i = x i) → b ≤ energy S d r x z := by
  have he : ∀ᶠ z : Fin n → ℝ in 𝓝 x, ∀ i ∈ S, 0 < z i :=
    S.eventually_all.mpr fun i hi =>
      (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hx i hi))
  obtain ⟨a, ha, he'⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨ρ, hρ, hρa⟩ := exists_between (lt_min ha hε)
  let K := Metric.sphere x ρ ∩ {z : Fin n → ℝ | ∀ i ∉ S, z i = x i}
  have hK : IsCompact K := by
    refine (isCompact_sphere x ρ).inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  have hk (z) (hz : z ∈ K) : ∀ i ∈ S, 0 < z i :=
    he' (show z ∈ Metric.ball x a from
      (Metric.mem_sphere.mp hz.1).trans_lt (lt_min_iff.mp hρa).1)
  have hcont : ContinuousOn (energy S d r x) K :=
    fun z hz => (energy_continuous d r hx (hk z hz)).continuousWithinAt
  have hpos : ∀ z ∈ K, 0 < energy S d r x z := by
    intro z hz
    refine energy_pos hd hr hx (hk z hz) hz.2 ?_
    intro hzx
    have h := Metric.mem_sphere.mp hz.1
    rw [hzx, dist_self] at h
    exact hρ.ne h
  obtain ⟨b, hb, hb'⟩ := hK.exists_forall_le' hcont hpos
  exact ⟨ρ, hρ, (lt_min_iff.mp hρa).2, b, hb,
    fun z hz hout => hb' z ⟨Metric.mem_sphere.mpr hz, hout⟩⟩

theorem decrease {f g : ℝ → ℝ} (hc : ContinuousOn f (Set.Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt f (g t) t)
    (hn : ∀ t, 0 < t → g t ≤ 0) : AntitoneOn f (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) hc
  · rw [interior_Ici]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    exact fun t ht => (hd t ht).deriv.trans_le (hn t ht)

/-- Every solution comes arbitrarily close to equilibrium. If it never
entered a given ball, its nonnegative energy would decrease at least
linearly for all positive time. -/
theorem enter {y : ℝ → Fin n → ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hcoer : ∀ v, c * ‖v‖ ^ 2 ≤ dissipation B d v)
    (hcont : ContinuousOn f (Set.Ici 0))
    (hder : ∀ t, 0 < t → HasDerivAt f (-dissipation B d (y t - x)) t)
    (hn : ∀ t, 0 ≤ t → 0 ≤ f t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 ≤ t ∧ dist (y t) x < δ := by
  by_contra! h
  let a := c * δ ^ 2
  have ha : 0 < a := by unfold a; positivity
  have hlow (t : ℝ) (ht : 0 < t) : a ≤ dissipation B d (y t - x) := by
    have hdist := h t ht.le
    rw [dist_eq_norm] at hdist
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hdist 2) hc.le).trans (hcoer _)
  have hdec : AntitoneOn (fun t => f t + t * a) (Set.Ici 0) :=
    decrease (g := fun t => -dissipation B d (y t - x) + 1 * a)
      (hcont.add (continuousOn_id.mul continuousOn_const))
      (fun t ht => (hder t ht).add ((hasDerivAt_id' t).mul_const a))
      (fun t ht => by linarith only [hlow t ht])
  obtain ⟨t, ht⟩ := exists_gt (max 0 (f 0 / a))
  obtain ⟨ht0, ht1⟩ := max_lt_iff.mp ht
  have hle : f t + t * a ≤ f 0 + 0 * a := hdec Set.self_mem_Ici ht0.le ht0.le
  linarith only [hle, hn t ht0.le, (div_lt_iff₀ ha).mp ht1]

/-- Energy monotonicity rules out crossing a small sphere. The same
radius of entry works for any solution and any nonnegative starting time. -/
theorem trapping (hd : ∀ i, 0 < d i) (hr : ∀ i, 0 < r i) (hx : ∀ i ∈ S, 0 < x i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ y : ℝ → Fin n → ℝ, ContinuousOn y (Set.Ici 0) →
      (∀ t, 0 ≤ t → ∀ i ∉ S, y t i = x i) →
      AntitoneOn (fun t => energy S d r x (y t)) (Set.Ici 0) →
      ∀ t, 0 ≤ t → dist (y t) x < δ → ∀ s, t ≤ s → dist (y s) x < ε := by
  obtain ⟨ρ, hρ, hρε, b, hb, hbar⟩ := barrier hd hr hx hε
  have hb' : energy S d r x x < b := by rwa [energy_self]
  have he : ∀ᶠ z in 𝓝 x, energy S d r x z < b :=
    (energy_continuous d r hx hx).eventually (gt_mem_nhds hb')
  obtain ⟨a, ha, hsmall⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min a ρ, lt_min ha hρ, ?_⟩
  intro y hy hout hmono t ht htδ s hts
  obtain ⟨hta, htρ⟩ := lt_min_iff.mp htδ
  by_contra! hs
  have hdist : ContinuousOn (fun z => dist (y z) x) (Set.Icc t s) :=
    ((continuous_id.dist (continuous_const (y := x))).comp_continuousOn hy).mono
      (fun _ h => ht.trans h.1)
  obtain ⟨z, hz, heq⟩ := intermediate_value_Icc hts hdist
    (show ρ ∈ Set.Icc (dist (y t) x) (dist (y s) x) from ⟨htρ.le, hρε.le.trans hs⟩)
  have hz0 := ht.trans hz.1
  have hmin := hbar (y z) heq (hout z hz0)
  exact (hmin.trans (hmono ht hz0 hz.1)).not_gt (hsmall (Metric.mem_ball.mpr hta))

end Lyapunov

open Lyapunov

theorem thm_2_2_1_global_stability_proof (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : VGStable B) (x : Fin n → ℝ) (hx : IsBEquilibrium B x)
    (S : Finset (Fin n)) (hxS : ∀ i, 0 < x i ↔ i ∈ S) :
    (∀ y : ℝ → Fin n → ℝ, ContinuousOn y (Set.Ici 0) →
      (∀ t, 0 ≤ t → ∀ i, 0 < y t i ↔ i ∈ S) → (∀ t, 0 ≤ t → ∀ i, i ∉ S → y t i = 0) →
      (∀ t, 0 < t → ∀ i ∈ S, HasDerivAt (fun s => y s i) (r i * y t i * (1 - (B *ᵥ y t) i)) t) →
      Filter.Tendsto y Filter.atTop (nhds x)) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ y : ℝ → Fin n → ℝ, ContinuousOn y (Set.Ici 0) →
      (∀ t, 0 ≤ t → ∀ i, 0 < y t i ↔ i ∈ S) → (∀ t, 0 ≤ t → ∀ i, i ∉ S → y t i = 0) →
      (∀ t, 0 < t → ∀ i ∈ S, HasDerivAt (fun s => y s i) (r i * y t i * (1 - (B *ᵥ y t) i)) t) →
      dist (y 0) x < δ → ∀ t, 0 ≤ t → dist (y t) x < ε := by
  obtain ⟨d, hd, hform⟩ := hB
  obtain ⟨c, hc, hlower⟩ := coercive (B := B) (d := d) (weighted_form hform)
  have hp : ∀ i ∈ S, 0 < x i := fun i hi => (hxS i).mpr hi
  have hout : ∀ i ∉ S, x i = 0 := fun i hi =>
    le_antisymm (le_of_not_gt (fun h => hi ((hxS i).mp h))) (hx.1 i)
  have run (y : ℝ → Fin n → ℝ) (hy : ContinuousOn y (Set.Ici 0))
      (hyS : ∀ t, 0 ≤ t → ∀ i, 0 < y t i ↔ i ∈ S)
      (hy0 : ∀ t, 0 ≤ t → ∀ i, i ∉ S → y t i = 0)
      (hsol : ∀ t, 0 < t → ∀ i ∈ S,
        HasDerivAt (fun s => y s i) (r i * y t i * (1 - (B *ᵥ y t) i)) t) :
      (∀ t, 0 ≤ t → ∀ i ∉ S, y t i = x i) ∧
        AntitoneOn (fun t => energy S d r x (y t)) (Set.Ici 0) ∧
        ∀ δ > (0 : ℝ), ∃ t : ℝ, 0 ≤ t ∧ dist (y t) x < δ := by
    have hypos (t) (ht : 0 ≤ t) : ∀ i ∈ S, 0 < y t i := fun i hi => (hyS t ht i).mpr hi
    have hcont : ContinuousOn (fun t => energy S d r x (y t)) (Set.Ici 0) :=
      fun t ht => (energy_continuous d r hp (hypos t ht)).comp_continuousWithinAt (hy t ht)
    have hder (t) (ht : 0 < t) : HasDerivAt (fun s => energy S d r x (y s))
        (-dissipation B d (y t - x)) t :=
      energy_deriv d hr hx hxS (hyS t ht.le) (hy0 t ht.le) (hsol t ht)
    refine ⟨fun t ht i hi => (hy0 t ht i hi).trans (hout i hi).symm, ?_, ?_⟩
    · exact decrease hcont hder fun t _ =>
        neg_nonpos.mpr ((mul_nonneg hc.le (sq_nonneg _)).trans (hlower _))
    · exact fun _ hδ => enter hc hlower hcont hder
        (fun t ht => energy_nonneg hd hr hp (hypos t ht)) hδ
  constructor
  · intro y hy hyS hy0 hsol
    obtain ⟨hfix, hdec, henter⟩ := run y hy hyS hy0 hsol
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨δ, hδ, htrap⟩ := trapping hd hr hp hε
    obtain ⟨t, ht, hnear⟩ := henter δ hδ
    exact ⟨t, htrap y hy hfix hdec t ht hnear⟩
  · intro ε hε
    obtain ⟨δ, hδ, htrap⟩ := trapping hd hr hp hε
    refine ⟨δ, hδ, ?_⟩
    intro y hy hyS hy0 hsol hnear
    obtain ⟨hfix, hdec, _⟩ := run y hy hyS hy0 hsol
    exact htrap y hy hfix hdec 0 le_rfl hnear

end
end SimplexGauge
