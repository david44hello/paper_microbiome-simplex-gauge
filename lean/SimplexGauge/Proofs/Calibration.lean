-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SimplexGauge.Defs.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Proofs of the calibration statements (Theorem 3.2(2)–(3), Corollary 3.4 ceiling, Theorem 4.4(1))
-/

@[expose] public section

namespace SimplexGauge

open Matrix MeasureTheory

variable {n : ℕ}

/-! ## Theorem 3.2(3), entrywise errors -/

theorem calib_theta_sub_dot (c c' : Fin n → ℝ) (α α' : ℝ) :
    (theta c' α' - theta c α) ⬝ᵥ (theta c' α' - theta c α) =
      ∑ k, (c' k - c k) ^ 2 + (α' - α) ^ 2 := by
  simp [dotProduct, theta, Fintype.sum_sum_type, sq]

theorem calib_entry_diff_le (Δ : Matrix (Fin n) (Fin n) ℝ) (c c' : Fin n → ℝ) (α α' : ℝ)
    (i j : Fin n) :
    |gaugeB α' Δ c' i j - gaugeB α Δ c i j| ≤
        Real.sqrt (1 + Δ i j ^ 2) * l2norm (theta c' α' - theta c α) := by
  have hb : (c' j - c j) ^ 2 ≤ ∑ k, (c' k - c k) ^ 2 :=
    Finset.single_le_sum (f := fun k => (c' k - c k) ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ j)
  have heq : gaugeB α' Δ c' i j - gaugeB α Δ c i j = (α' - α) * Δ i j + (c' j - c j) := by
    simp only [gaugeB, Matrix.of_apply]; ring
  rw [heq, l2norm, calib_theta_sub_dot, ← Real.sqrt_mul (by positivity)]
  apply Real.abs_le_sqrt
  have h1 := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 1 + Δ i j ^ 2)
  nlinarith [sq_nonneg ((α' - α) - (c' j - c j) * Δ i j)]

theorem calib_sign_eq_of_abs_sub_lt {a b : ℝ} (h : |b - a| < |a|) :
    SignType.sign b = SignType.sign a := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [abs_lt, abs_of_neg ha] at h
    have hb : b < 0 := by linarith [h.2]
    rw [sign_neg ha, sign_neg hb]
  · subst ha
    rw [abs_zero] at h
    exact absurd h (not_lt.mpr (abs_nonneg _))
  · rw [abs_lt, abs_of_pos ha] at h
    have hb : 0 < b := by linarith [h.1]
    rw [sign_pos ha, sign_pos hb]

theorem thm_3_2_3_entrywise_proof (Δ : Matrix (Fin n) (Fin n) ℝ) (c c' : Fin n → ℝ) (α α' : ℝ)
    (i j : Fin n) :
    |gaugeB α' Δ c' i j - gaugeB α Δ c i j| ≤
        Real.sqrt (1 + Δ i j ^ 2) * l2norm (theta c' α' - theta c α) ∧
      (l2norm (theta c' α' - theta c α) < |gaugeB α Δ c i j| / Real.sqrt (1 + Δ i j ^ 2) →
        SignType.sign (gaugeB α' Δ c' i j) = SignType.sign (gaugeB α Δ c i j)) := by
  refine ⟨calib_entry_diff_le Δ c c' α α' i j, fun h => ?_⟩
  have hpos : 0 < Real.sqrt (1 + Δ i j ^ 2) := Real.sqrt_pos.mpr (by positivity)
  apply calib_sign_eq_of_abs_sub_lt
  calc |gaugeB α' Δ c' i j - gaugeB α Δ c i j|
      ≤ Real.sqrt (1 + Δ i j ^ 2) * l2norm (theta c' α' - theta c α) :=
        calib_entry_diff_le Δ c c' α α' i j
    _ < Real.sqrt (1 + Δ i j ^ 2) * (|gaugeB α Δ c i j| / Real.sqrt (1 + Δ i j ^ 2)) :=
        mul_lt_mul_of_pos_left h hpos
    _ = |gaugeB α Δ c i j| := by field_simp

/-! ## Theorem 3.2(2), uniqueness and rank -/

theorem calib_rank_eq_card_iff_ker {m : ℕ} {κ : Type*} [Fintype κ] (Q : Matrix (Fin m) κ ℝ) :
    Q.rank = Fintype.card κ ↔ ∀ v, Q *ᵥ v = 0 → v = 0 := by
  have h := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h
  have key : (∀ v, Q *ᵥ v = 0 → v = 0) ↔ LinearMap.ker Q.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    simp only [Matrix.mulVecLin_apply]
  rw [key, ← Submodule.finrank_eq_zero, Matrix.rank]
  constructor <;> intro <;> omega

theorem calib_rank_eq_iff_ker {m k : ℕ} {κ : Type*} [Fintype κ] (Q : Matrix (Fin m) κ ℝ)
    (hk : Fintype.card κ = k) : Q.rank = k ↔ ∀ v, Q *ᵥ v = 0 → v = 0 := by
  subst hk
  exact calib_rank_eq_card_iff_ker Q

theorem calib_subsingleton_iff_ker {m : ℕ} {κ : Type*} [Fintype κ] (Q : Matrix (Fin m) κ ℝ)
    (y : Fin m → ℝ) (θ0 : κ → ℝ) (h0 : Q *ᵥ θ0 = y) :
    {θ | Q *ᵥ θ = y}.Subsingleton ↔ ∀ v, Q *ᵥ v = 0 → v = 0 := by
  constructor
  · intro hs v hv
    have h1 : Q *ᵥ (θ0 + v) = y := by rw [Matrix.mulVec_add, hv, add_zero, h0]
    have h2 : θ0 + v = θ0 := hs (show θ0 + v ∈ {θ | Q *ᵥ θ = y} from h1)
      (show θ0 ∈ {θ | Q *ᵥ θ = y} from h0)
    calc v = θ0 + v - θ0 := by abel
      _ = θ0 - θ0 := by rw [h2]
      _ = 0 := sub_self _
  · intro hker θ1 h1 θ2 h2
    have h1' : Q *ᵥ θ1 = y := h1
    have h2' : Q *ᵥ θ2 = y := h2
    have h3 : Q *ᵥ (θ1 - θ2) = 0 := by rw [Matrix.mulVec_sub, h1', h2', sub_self]
    exact sub_eq_zero.mp (hker _ h3)

/-- The averaged contrast column `δ̄` of the design. -/
noncomputable def calibDbar {m : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ) (S : Fin m → Finset (Fin n))
    (P : Fin m → Fin n → ℝ) : Fin m → ℝ :=
  fun a => ((S a).card : ℝ)⁻¹ * ∑ i ∈ S a, (Δ *ᵥ P a) i

theorem calib_designQ_mulVec {m : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ)
    (S : Fin m → Finset (Fin n)) (P : Fin m → Fin n → ℝ) (θ : Fin n ⊕ Unit → ℝ) :
    designQ Δ S P *ᵥ θ =
      designP P *ᵥ (fun j => θ (Sum.inl j)) + θ (Sum.inr ()) • calibDbar Δ S P := by
  ext a
  simp [designQ, designP, calibDbar, mulVec, dotProduct, Fintype.sum_sum_type]
  ring

theorem calib_rank_designQ_iff {m : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ)
    (S : Fin m → Finset (Fin n)) (P : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (c : Fin n → ℝ)
    (α : ℝ) (hα : α ≠ 0) (hsol : designQ Δ S P *ᵥ theta c α = y) :
    (designQ Δ S P).rank = n + 1 ↔
      (designP P).rank = n ∧ y ∉ Set.range (designP P).mulVec := by
  have hcQ : Fintype.card (Fin n ⊕ Unit) = n + 1 := by simp
  have hcP : Fintype.card (Fin n) = n := by simp
  have hy : y = designP P *ᵥ c + α • calibDbar Δ S P := by
    rw [← hsol, calib_designQ_mulVec]
    rfl
  rw [calib_rank_eq_iff_ker _ hcQ, calib_rank_eq_iff_ker _ hcP]
  constructor
  · intro hQ
    refine ⟨fun v hv => ?_, ?_⟩
    · have h0 : designQ Δ S P *ᵥ (Sum.elim v (fun _ => 0)) = 0 := by
        rw [calib_designQ_mulVec]
        simp [hv]
      have h1 := hQ _ h0
      funext j
      simpa using congrFun h1 (Sum.inl j)
    · rintro ⟨v, hv⟩
      have h0 : designQ Δ S P *ᵥ (theta c α - Sum.elim v (fun _ => 0)) = 0 := by
        rw [Matrix.mulVec_sub, hsol, calib_designQ_mulVec]
        simp [hv]
      have h1 := congrFun (hQ _ h0) (Sum.inr ())
      simp [theta] at h1
      exact hα h1
  · rintro ⟨hP, hyr⟩ θ hθ
    rw [calib_designQ_mulVec] at hθ
    by_cases ht : θ (Sum.inr ()) = 0
    · rw [ht, zero_smul, add_zero] at hθ
      have hv := hP _ hθ
      funext x
      cases x with
      | inl j => exact congrFun hv j
      | inr u => cases u; exact ht
    · exfalso
      apply hyr
      refine ⟨c - (α / θ (Sum.inr ())) • (fun j => θ (Sum.inl j)), ?_⟩
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hy]
      ext a
      have h1 := congrFun hθ a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h2 : (designP P *ᵥ fun j => θ (Sum.inl j)) a =
          -(θ (Sum.inr ()) * calibDbar Δ S P a) := by linarith
      rw [h2, mul_neg, sub_neg_eq_add, ← mul_assoc, div_mul_cancel₀ α ht]

theorem thm_3_2_2_rank_proof {m : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ) (S : Fin m → Finset (Fin n))
    (P : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (c : Fin n → ℝ) (α : ℝ) (hα : α ≠ 0)
    (hsol : designQ Δ S P *ᵥ theta c α = y) :
    ({θ | designQ Δ S P *ᵥ θ = y}.Subsingleton ↔ (designQ Δ S P).rank = n + 1) ∧
      ((designQ Δ S P).rank = n + 1 ↔
        (designP P).rank = n ∧ y ∉ Set.range (designP P).mulVec) ∧
      ((designQ Δ S P).rank = n + 1 → n + 1 ≤ m) := by
  have hcQ : Fintype.card (Fin n ⊕ Unit) = n + 1 := by simp
  refine ⟨?_, calib_rank_designQ_iff Δ S P y c α hα hsol, fun h => ?_⟩
  · rw [calib_subsingleton_iff_ker _ y _ hsol, calib_rank_eq_iff_ker _ hcQ]
  · have := Matrix.rank_le_card_height (designQ Δ S P)
    simp only [Fintype.card_fin] at this
    omega

/-! ## Norm and `σ_min` lemmas -/

theorem calib_dot_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem calib_dot_self_pos {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  rcases (calib_dot_self_nonneg v).lt_or_eq with h | h
  · exact h
  · exact absurd (dotProduct_self_eq_zero.mp h.symm) hv

theorem calib_l2norm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ l2norm v :=
  Real.sqrt_nonneg _

theorem calib_l2norm_pos {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) : 0 < l2norm v :=
  Real.sqrt_pos.mpr (calib_dot_self_pos hv)

theorem calib_l2norm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) : l2norm v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (calib_dot_self_nonneg v)

theorem calib_l2norm_smul {ι : Type*} [Fintype ι] (t : ℝ) (v : ι → ℝ) :
    l2norm (t • v) = |t| * l2norm v := by
  rw [l2norm, l2norm, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg t), Real.sqrt_mul_self_eq_abs]

theorem calib_smin_bdd {ι κ : Type*} [Fintype ι] [Fintype κ] (Q : Matrix ι κ ℝ) :
    BddBelow (Set.range fun v : {v : κ → ℝ // v ≠ 0} => l2norm (Q *ᵥ v.1) / l2norm v.1) :=
  ⟨0, by rintro _ ⟨v, rfl⟩; exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩

theorem calib_smin_le_ratio {ι κ : Type*} [Fintype ι] [Fintype κ] (Q : Matrix ι κ ℝ)
    {v : κ → ℝ} (hv : v ≠ 0) : smin Q ≤ l2norm (Q *ᵥ v) / l2norm v :=
  ciInf_le (calib_smin_bdd Q) ⟨v, hv⟩

theorem calib_smin_le {ι κ : Type*} [Fintype ι] [Fintype κ] (Q : Matrix ι κ ℝ) {v : κ → ℝ}
    (hv : v ≠ 0) : smin Q * l2norm v ≤ l2norm (Q *ᵥ v) := by
  have hp := calib_l2norm_pos hv
  calc smin Q * l2norm v ≤ (l2norm (Q *ᵥ v) / l2norm v) * l2norm v :=
        mul_le_mul_of_nonneg_right (calib_smin_le_ratio Q hv) hp.le
    _ = l2norm (Q *ᵥ v) := div_mul_cancel₀ _ hp.ne'

theorem calib_unit_sphere_compact {κ : Type*} [Fintype κ] :
    IsCompact {v : κ → ℝ | v ⬝ᵥ v = 1} := by
  have hcont : Continuous fun v : κ → ℝ => v ⬝ᵥ v := continuous_id.dotProduct continuous_id
  have hclosed : IsClosed {v : κ → ℝ | v ⬝ᵥ v = 1} := isClosed_eq hcont continuous_const
  refine (isCompact_closedBall (0 : κ → ℝ) 1).of_isClosed_subset hclosed ?_
  intro v hv
  rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
  intro i
  rw [Real.dist_eq, Pi.zero_apply, sub_zero]
  have h1 : v i ^ 2 ≤ v ⬝ᵥ v := by
    have := Finset.single_le_sum (f := fun k => v k * v k) (fun k _ => mul_self_nonneg (v k))
      (Finset.mem_univ i)
    simpa [dotProduct, sq] using this
  rw [show v ⬝ᵥ v = 1 from hv] at h1
  have := Real.abs_le_sqrt h1
  rwa [Real.sqrt_one] at this

theorem calib_smin_attained {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (Q : Matrix ι κ ℝ) : ∃ v0 : κ → ℝ, v0 ≠ 0 ∧ smin Q = l2norm (Q *ᵥ v0) / l2norm v0 := by
  classical
  obtain ⟨k⟩ := ‹Nonempty κ›
  have hne : ({v : κ → ℝ | v ⬝ᵥ v = 1}).Nonempty :=
    ⟨Pi.single k 1, by simp⟩
  have hf : Continuous fun v : κ → ℝ => l2norm (Q *ᵥ v) :=
    Real.continuous_sqrt.comp ((continuous_const.matrix_mulVec continuous_id).dotProduct
      (continuous_const.matrix_mulVec continuous_id))
  obtain ⟨v0, hv0, hmin⟩ := calib_unit_sphere_compact.exists_isMinOn hne hf.continuousOn
  have hv0' : v0 ⬝ᵥ v0 = 1 := hv0
  have hn0 : l2norm v0 = 1 := by rw [l2norm, hv0', Real.sqrt_one]
  have hz : v0 ≠ 0 := by
    intro h; rw [h, dotProduct_zero] at hv0'; exact zero_ne_one hv0'
  refine ⟨v0, hz, le_antisymm (calib_smin_le_ratio Q hz) ?_⟩
  have : Nonempty {v : κ → ℝ // v ≠ 0} := ⟨⟨v0, hz⟩⟩
  apply le_ciInf
  rintro ⟨w, hw⟩
  have hpw := calib_l2norm_pos hw
  have hu : (l2norm w)⁻¹ • w ∈ {v : κ → ℝ | v ⬝ᵥ v = 1} := by
    show ((l2norm w)⁻¹ • w) ⬝ᵥ ((l2norm w)⁻¹ • w) = 1
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← calib_l2norm_sq w]
    field_simp
  have h1 : l2norm (Q *ᵥ v0) ≤ l2norm (Q *ᵥ ((l2norm w)⁻¹ • w)) := hmin hu
  show l2norm (Q *ᵥ v0) / l2norm v0 ≤ l2norm (Q *ᵥ w) / l2norm w
  rw [Matrix.mulVec_smul, calib_l2norm_smul, abs_of_pos (inv_pos.mpr hpw)] at h1
  rw [hn0, div_one]
  calc l2norm (Q *ᵥ v0) ≤ (l2norm w)⁻¹ * l2norm (Q *ᵥ w) := h1
    _ = l2norm (Q *ᵥ w) / l2norm w := by ring

/-! ## Theorem 3.2(3), worst-case bound -/

theorem calib_gram_ker {m : ℕ} {κ : Type*} [Fintype κ] (Q : Matrix (Fin m) κ ℝ)
    (hker : ∀ v, Q *ᵥ v = 0 → v = 0) : ∀ v, (Qᵀ * Q) *ᵥ v = 0 → v = 0 := by
  intro v hv
  apply hker
  have h1 : v ⬝ᵥ ((Qᵀ * Q) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h1
  exact dotProduct_self_eq_zero.mp h1

theorem calib_gram_isUnit {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Q : Matrix (Fin m) κ ℝ) (hker : ∀ v, Q *ᵥ v = 0 → v = 0) : IsUnit (Qᵀ * Q) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have := calib_gram_ker Q hker (v - w) (by rw [Matrix.mulVec_sub, hvw, sub_self])
  exact sub_eq_zero.mp this

theorem calib_gram_det {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Q : Matrix (Fin m) κ ℝ) (hker : ∀ v, Q *ᵥ v = 0 → v = 0) : IsUnit (Qᵀ * Q).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (calib_gram_isUnit Q hker)

theorem calib_pinv_mul {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (Q : Matrix (Fin m) κ ℝ)
    (hker : ∀ v, Q *ᵥ v = 0 → v = 0) : pinv Q * Q = 1 := by
  rw [pinv, Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul (A := Qᵀ * Q) (calib_gram_det Q hker)

theorem calib_proj_dot_le {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Q : Matrix (Fin m) κ ℝ) (hker : ∀ v, Q *ᵥ v = 0 → v = 0) (η : Fin m → ℝ) :
    (Q *ᵥ (pinv Q *ᵥ η)) ⬝ᵥ (Q *ᵥ (pinv Q *ᵥ η)) ≤ η ⬝ᵥ η := by
  have hG : (Qᵀ * Q) *ᵥ (pinv Q *ᵥ η) = Qᵀ *ᵥ η := by
    rw [pinv, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv (A := Qᵀ * Q) (calib_gram_det Q hker), Matrix.one_mul]
  have hx : (Q *ᵥ (pinv Q *ᵥ η)) ⬝ᵥ (Q *ᵥ (pinv Q *ᵥ η)) = (Q *ᵥ (pinv Q *ᵥ η)) ⬝ᵥ η := by
    have e1 : (pinv Q *ᵥ η) ⬝ᵥ ((Qᵀ * Q) *ᵥ (pinv Q *ᵥ η)) =
        (Q *ᵥ (pinv Q *ᵥ η)) ⬝ᵥ (Q *ᵥ (pinv Q *ᵥ η)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have e2 : (pinv Q *ᵥ η) ⬝ᵥ (Qᵀ *ᵥ η) = (Q *ᵥ (pinv Q *ᵥ η)) ⬝ᵥ η := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [← e1, hG, e2]
  set x := Q *ᵥ (pinv Q *ᵥ η) with hxdef
  have hcs : (x ⬝ᵥ η) ^ 2 ≤ (x ⬝ᵥ x) * (η ⬝ᵥ η) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x η
    simpa [dotProduct, sq] using this
  rw [← hx] at hcs
  have hA := calib_dot_self_nonneg x
  have hB := calib_dot_self_nonneg η
  rcases hA.lt_or_eq with hpos | hzero
  · have : (x ⬝ᵥ x) * (x ⬝ᵥ x) ≤ (x ⬝ᵥ x) * (η ⬝ᵥ η) := by rw [← sq]; exact hcs
    exact le_of_mul_le_mul_left this hpos
  · rw [← hzero]; exact hB

theorem calib_proj_norm_le {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Q : Matrix (Fin m) κ ℝ) (hker : ∀ v, Q *ᵥ v = 0 → v = 0) (η : Fin m → ℝ) :
    l2norm (Q *ᵥ (pinv Q *ᵥ η)) ≤ l2norm η :=
  Real.sqrt_le_sqrt (calib_proj_dot_le Q hker η)

theorem thm_3_2_3_worst_case_proof {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Q : Matrix (Fin m) κ ℝ) (hQ : Q.rank = Fintype.card κ) (σ : ℝ) (hσ : 0 ≤ σ) :
    (∀ θ η, pinv Q *ᵥ (Q *ᵥ θ + η) - θ = pinv Q *ᵥ η) ∧
      IsGreatest {t | ∃ η : Fin m → ℝ, l2norm η ≤ σ ∧ t = l2norm (pinv Q *ᵥ η)}
        (σ / smin Q) := by
  have hker := (calib_rank_eq_card_iff_ker Q).mp hQ
  have hPQ := calib_pinv_mul Q hker
  refine ⟨fun θ η => ?_, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
    abel
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have : IsEmpty {v : κ → ℝ // v ≠ 0} :=
      ⟨fun v => v.2 (funext fun i => isEmptyElim i)⟩
    have hs : smin Q = 0 := Real.iInf_of_isEmpty _
    have hz : ∀ v : κ → ℝ, l2norm v = 0 := fun v => by simp [l2norm, dotProduct]
    refine ⟨⟨0, by simp [l2norm, hσ], by rw [hs, div_zero, hz]⟩, ?_⟩
    rintro t ⟨η, -, rfl⟩
    rw [hz, hs, div_zero]
  · obtain ⟨v0, hv0, hs⟩ := calib_smin_attained Q
    have hQv0 : Q *ᵥ v0 ≠ 0 := fun h => hv0 (hker _ h)
    have hn1 := calib_l2norm_pos hQv0
    have hn0 := calib_l2norm_pos hv0
    have hspos : 0 < smin Q := by rw [hs]; exact div_pos hn1 hn0
    refine ⟨⟨(σ / l2norm (Q *ᵥ v0)) • (Q *ᵥ v0), ?_, ?_⟩, ?_⟩
    · apply le_of_eq
      rw [calib_l2norm_smul, abs_of_nonneg (div_nonneg hσ hn1.le), div_mul_cancel₀ _ hn1.ne']
    · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec, calib_l2norm_smul,
        abs_of_nonneg (div_nonneg hσ hn1.le), hs, div_div_eq_mul_div]
      ring
    · rintro t ⟨η, hη, rfl⟩
      rw [le_div_iff₀ hspos]
      by_cases hv : pinv Q *ᵥ η = 0
      · rw [hv]
        have : l2norm (0 : κ → ℝ) = 0 := by simp [l2norm]
        rw [this, zero_mul]
        exact hσ
      · calc l2norm (pinv Q *ᵥ η) * smin Q = smin Q * l2norm (pinv Q *ᵥ η) := mul_comm _ _
          _ ≤ l2norm (Q *ᵥ (pinv Q *ᵥ η)) := calib_smin_le Q hv
          _ ≤ l2norm η := calib_proj_norm_le Q hker η
          _ ≤ σ := hη

/-! ## Theorem 3.2(3), Gauss–Markov formula -/

theorem calib_sq_expand {m : ℕ} {κ : Type*} [Fintype κ] (M : Matrix κ (Fin m) ℝ)
    (e : Fin m → ℝ) :
    (M *ᵥ e) ⬝ᵥ (M *ᵥ e) = ∑ k, ∑ i, ∑ j, (M k i * M k j) * (e i * e j) := by
  simp only [dotProduct, mulVec, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

theorem calib_norm_sq_le_frob {m : ℕ} {κ : Type*} [Fintype κ] (M : Matrix κ (Fin m) ℝ)
    (e : Fin m → ℝ) :
    (M *ᵥ e) ⬝ᵥ (M *ᵥ e) ≤ (∑ k, ∑ i, M k i * M k i) * (e ⬝ᵥ e) := by
  rw [Finset.sum_mul]
  show ∑ k, (M *ᵥ e) k * (M *ᵥ e) k ≤ _
  apply Finset.sum_le_sum
  intro k _
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => M k i) e
  simpa [dotProduct, mulVec, sq] using this

theorem calib_trace_pinv {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Q : Matrix (Fin m) κ ℝ) (hker : ∀ v, Q *ᵥ v = 0 → v = 0) :
    ∑ k, ∑ i, pinv Q k i * pinv Q k i = ((Qᵀ * Q)⁻¹).trace := by
  have h1 : pinv Q * (pinv Q)ᵀ = ((Qᵀ * Q)⁻¹)ᵀ := by
    rw [pinv, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Qᵀ Q, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul (A := Qᵀ * Q) (calib_gram_det Q hker), Matrix.one_mul]
  calc ∑ k, ∑ i, pinv Q k i * pinv Q k i = (pinv Q * (pinv Q)ᵀ).trace := by
        simp [Matrix.trace, Matrix.mul_apply]
    _ = _ := by rw [h1, Matrix.trace_transpose]

theorem thm_3_2_3_gauss_markov_proof {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Q : Matrix (Fin m) κ ℝ) (hQ : Q.rank = Fintype.card κ) (η : Ω → Fin m → ℝ) (σ : ℝ)
    (hint : ∀ i j, Integrable (fun ω => η ω i * η ω j) μ)
    (hint1 : ∀ i, Integrable (fun ω => η ω i) μ)
    (hmean : ∀ i, ∫ ω, η ω i ∂μ = 0)
    (hcov : ∀ i j, ∫ ω, η ω i * η ω j ∂μ = if i = j then σ ^ 2 else 0) :
    ∫ ω, l2norm (pinv Q *ᵥ η ω) ^ 2 ∂μ = σ ^ 2 * ((Qᵀ * Q)⁻¹).trace ∧
      σ ^ 2 / smin Q ^ 2 ≤ σ ^ 2 * ((Qᵀ * Q)⁻¹).trace := by
  have hker := (calib_rank_eq_card_iff_ker Q).mp hQ
  constructor
  · have hpt : ∀ ω, l2norm (pinv Q *ᵥ η ω) ^ 2 =
        ∑ k, ∑ i, ∑ j, (pinv Q k i * pinv Q k j) * (η ω i * η ω j) := fun ω => by
      rw [calib_l2norm_sq, calib_sq_expand]
    simp_rw [hpt]
    have hI3 : ∀ k i j, Integrable (fun ω => (pinv Q k i * pinv Q k j) * (η ω i * η ω j)) μ :=
      fun k i j => (hint i j).const_mul _
    have hI2 : ∀ k i,
        Integrable (fun ω => ∑ j, (pinv Q k i * pinv Q k j) * (η ω i * η ω j)) μ :=
      fun k i => integrable_finsetSum _ fun j _ => hI3 k i j
    have hI1 : ∀ k,
        Integrable (fun ω => ∑ i, ∑ j, (pinv Q k i * pinv Q k j) * (η ω i * η ω j)) μ :=
      fun k => integrable_finsetSum _ fun i _ => hI2 k i
    have hk : ∀ k, ∫ ω, ∑ i, ∑ j, (pinv Q k i * pinv Q k j) * (η ω i * η ω j) ∂μ =
        ∑ i, pinv Q k i * pinv Q k i * σ ^ 2 := by
      intro k
      rw [integral_finsetSum _ fun i _ => hI2 k i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hI3 k i j]
      simp_rw [integral_const_mul, hcov]
      simp [mul_ite]
    rw [integral_finsetSum _ fun k _ => hI1 k, Finset.sum_congr rfl fun k _ => hk k,
      ← calib_trace_pinv Q hker, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · obtain ⟨⟨e, he, hval⟩, -⟩ := (thm_3_2_3_worst_case_proof Q hQ 1 zero_le_one).2
    have hfrob : 0 ≤ ∑ k, ∑ i, pinv Q k i * pinv Q k i :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hee : e ⬝ᵥ e ≤ 1 := by
      rw [← calib_l2norm_sq]
      nlinarith [calib_l2norm_nonneg e]
    have h1 : (1 / smin Q) ^ 2 ≤ ((Qᵀ * Q)⁻¹).trace := by
      rw [hval, calib_l2norm_sq, ← calib_trace_pinv Q hker]
      calc _ ≤ (∑ k, ∑ i, pinv Q k i * pinv Q k i) * (e ⬝ᵥ e) := calib_norm_sq_le_frob _ e
        _ ≤ (∑ k, ∑ i, pinv Q k i * pinv Q k i) * 1 := mul_le_mul_of_nonneg_left hee hfrob
        _ = _ := mul_one _
    calc σ ^ 2 / smin Q ^ 2 = σ ^ 2 * (1 / smin Q) ^ 2 := by ring
      _ ≤ σ ^ 2 * ((Qᵀ * Q)⁻¹).trace := mul_le_mul_of_nonneg_left h1 (sq_nonneg σ)

/-! ## After Corollary 3.4: the absolute ceiling -/

theorem cor_3_4_ceiling_proof {N : ℕ} (hn : 0 < n) (Δ : Matrix (Fin n) (Fin n) ℝ)
    (S : Fin N → Finset (Fin n)) (P : Fin N → Fin n → ℝ)
    (hP : ∀ a, (∀ j, 0 ≤ P a j) ∧ ∑ j, P a j = 1) :
    smin (designQ Δ S P) ≤ smin (designP P) ∧
      smin (designP P) ≤ Real.sqrt (∑ a, ∑ j, P a j ^ 2) / Real.sqrt n ∧
      Real.sqrt (∑ a, ∑ j, P a j ^ 2) / Real.sqrt n ≤ Real.sqrt (N / n) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · have : Nonempty {v : Fin n → ℝ // v ≠ 0} := ⟨⟨Pi.single ⟨0, hn⟩ 1, by simp⟩⟩
    apply le_ciInf
    intro w
    have hw' : (Sum.elim w.1 (fun _ => 0) : Fin n ⊕ Unit → ℝ) ≠ 0 := by
      intro h
      apply w.2
      funext j
      simpa using congrFun h (Sum.inl j)
    have hQ : designQ Δ S P *ᵥ Sum.elim w.1 (fun _ => 0) = designP P *ᵥ w.1 := by
      rw [calib_designQ_mulVec]
      simp
    have hn' : l2norm (Sum.elim w.1 (fun _ : Unit => (0 : ℝ))) = l2norm w.1 := by
      simp [l2norm, dotProduct, Fintype.sum_sum_type]
    calc smin (designQ Δ S P) ≤ _ := calib_smin_le_ratio _ hw'
      _ = _ := by rw [hQ, hn']
  · obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ (fun j => ∑ a, P a j ^ 2)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hne : (Pi.single j0 1 : Fin n → ℝ) ≠ 0 := by simp
    have hcol : l2norm (designP P *ᵥ Pi.single j0 1) = Real.sqrt (∑ a, P a j0 ^ 2) := by
      simp [l2norm, dotProduct, designP, sq]
    have hone : l2norm (Pi.single j0 (1 : ℝ)) = 1 := by simp [l2norm]
    have hsum : (n : ℝ) * ∑ a, P a j0 ^ 2 ≤ ∑ a, ∑ j, P a j ^ 2 := by
      rw [Finset.sum_comm]
      calc (n : ℝ) * ∑ a, P a j0 ^ 2 = ∑ _j : Fin n, ∑ a, P a j0 ^ 2 := by simp
        _ ≤ ∑ j, ∑ a, P a j ^ 2 := Finset.sum_le_sum fun j _ => hj0 j (Finset.mem_univ j)
    calc smin (designP P) ≤ l2norm (designP P *ᵥ Pi.single j0 1) / l2norm (Pi.single j0 (1 : ℝ)) :=
          calib_smin_le_ratio _ hne
      _ = Real.sqrt (∑ a, P a j0 ^ 2) := by rw [hcol, hone, div_one]
      _ ≤ Real.sqrt ((∑ a, ∑ j, P a j ^ 2) / n) :=
          Real.sqrt_le_sqrt (by rw [le_div_iff₀ hnpos]; linarith [hsum])
      _ = Real.sqrt (∑ a, ∑ j, P a j ^ 2) / Real.sqrt n := Real.sqrt_div' _ hnpos.le
  · have hF : ∑ a, ∑ j, P a j ^ 2 ≤ (N : ℝ) := by
      calc ∑ a, ∑ j, P a j ^ 2 ≤ ∑ _a : Fin N, (1 : ℝ) := by
            refine Finset.sum_le_sum fun a _ => ?_
            calc ∑ j, P a j ^ 2 ≤ ∑ j, P a j := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  have h0 := (hP a).1 j
                  have h1 : P a j ≤ ∑ k, P a k :=
                    Finset.single_le_sum (f := fun k => P a k) (fun k _ => (hP a).1 k)
                      (Finset.mem_univ j)
                  rw [(hP a).2] at h1
                  nlinarith
              _ = 1 := (hP a).2
        _ = N := by simp
    rw [← Real.sqrt_div' _ hnpos.le]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hF hnpos.le)


end SimplexGauge
