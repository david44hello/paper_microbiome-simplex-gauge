-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SimplexGauge.Defs.Basic
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Star.Real

open Matrix
open scoped Matrix

namespace SimplexGauge.Slice
public section
variable {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)

/-- Symmetric pencil for a fixed diagonal weight. -/
def pencil (p : ℝ × (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal d * gaugeB p.1 B p.2 + (gaugeB p.1 B p.2)ᵀ * diagonal d

theorem hermitian (p : ℝ × (Fin n → ℝ)) : (pencil B d p).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp [pencil, diagonal_mul, mul_diagonal]
  ring

theorem add_mem {p q : ℝ × (Fin n → ℝ)}
    (hp : p ∈ lmiSlice B d) (hq : q ∈ lmiSlice B d) : p + q ∈ lmiSlice B d := by
  have h : pencil B d (p + q) = pencil B d p + pencil B d q := by
    ext i j
    simp [pencil, gaugeB, diagonal_mul, mul_diagonal]
    ring
  refine ⟨add_pos hp.1 hq.1, show (pencil B d (p + q)).PosDef from ?_⟩
  rw [h]
  exact hp.2.add hq.2

theorem scale_mem {p : ℝ × (Fin n → ℝ)} {a : ℝ}
    (hp : p ∈ lmiSlice B d) (ha : 0 < a) : a • p ∈ lmiSlice B d := by
  have h : pencil B d (a • p) = a • pencil B d p := by
    ext i j
    simp [pencil, gaugeB, diagonal_mul, mul_diagonal]
    ring
  refine ⟨mul_pos ha hp.1, show (pencil B d (a • p)).PosDef from ?_⟩
  rw [h]
  exact hp.2.smul ha

theorem convex : Convex ℝ (lmiSlice B d) := by
  apply convex_iff_forall_pos.mpr
  intro p hp q hq a b ha hb _
  exact add_mem B d (scale_mem B d hp ha) (scale_mem B d hq hb)

/-- Openness is relative to the parameters of the symmetric pencil. -/
theorem isOpen_slice : IsOpen (lmiSlice B d) := by
  let f : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) → ℝ :=
    fun z => z.2 ⬝ᵥ (pencil B d z.1 *ᵥ z.2)
  have hc : Continuous f := by
    simp only [f, dotProduct, mulVec, pencil, Matrix.add_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.transpose_apply, gaugeB, Matrix.of_apply]
    fun_prop
  apply isOpen_iff_forall_mem_open.mpr
  intro p hp
  have hincl : ({p} : Set (ℝ × (Fin n → ℝ))) ×ˢ Metric.sphere (0 : Fin n → ℝ) 1 ⊆
      f ⁻¹' Set.Ioi 0 := by
    rintro ⟨q, v⟩ ⟨(rfl : q = p), hv⟩
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    change 0 < v ⬝ᵥ (pencil B d q *ᵥ v)
    simpa only [star_trivial, pencil] using hp.2.dotProduct_mulVec_pos hv0
  obtain ⟨U, V, hu, _, hpU, hV, huv⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _)
      (isOpen_Ioi.preimage hc) hincl
  refine ⟨U ∩ {q | 0 < q.1}, ?_, hu.inter (isOpen_lt continuous_const continuous_fst),
    Set.singleton_subset_iff.mp hpU, hp.1⟩
  rintro q ⟨hq, ha⟩
  refine ⟨ha, Matrix.PosDef.of_dotProduct_mulVec_pos (hermitian B d q) ?_⟩
  intro v hv
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hs : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have ht : 0 < (‖v‖⁻¹ • v) ⬝ᵥ (pencil B d q *ᵥ (‖v‖⁻¹ • v)) :=
    huv (Set.mk_mem_prod hq (hV hs))
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at ht
  rw [star_trivial]
  exact pos_of_mul_pos_right (pos_of_mul_pos_right ht (inv_pos.mpr hn).le) (inv_pos.mpr hn).le

end
end SimplexGauge.Slice

namespace SimplexGauge
public section
variable {n : ℕ}

theorem thm_2_2_3_lmi_cone_proof (B : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    IsOpen (lmiSlice B d) ∧ Convex ℝ (lmiSlice B d) ∧
      ∀ t : ℝ, 0 < t → ∀ pc ∈ lmiSlice B d, t • pc ∈ lmiSlice B d := by
  have _positiveWeights := hd
  exact ⟨Slice.isOpen_slice B d, Slice.convex B d,
    fun _ ht _ hp => Slice.scale_mem B d hp ht⟩

end
end SimplexGauge
