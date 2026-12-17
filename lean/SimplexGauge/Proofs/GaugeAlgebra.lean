-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SimplexGauge.Defs.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# Gauge algebra: elementary proofs of the projective gauge statements

Proofs of the algebraic rows of `SimplexGauge.Paper.Statements`: the normalized setup (§1.3), the
projection onto `𝒢^⊥`, the completeness converse and uniqueness of Theorem 2.3, the sign lock
(2a), the two Remark 2.4 examples, the no-flip example of Theorem 3.1, and the spike-in
calibration identities of Theorem 3.2 and Remark 3.3.
-/

@[expose] public section

namespace SimplexGauge

open Matrix

variable {n : ℕ}

/-! ## General lemmas -/

/-- The columns of `Π_{𝒢^⊥}(M)` sum to zero. -/
theorem projPerp_colsum (M : Matrix (Fin n) (Fin n) ℝ) : InGaugePerp (projPerp M) := by
  intro j
  simp only [projPerp, Matrix.of_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [← mul_assoc, mul_inv_cancel₀ hn', one_mul, sub_self]

/-- `(Π_{𝒢^⊥}(M) v)_i = (M v)_i - gᵀ v`, with `g` the column-mean vector of `M`. -/
theorem projPerp_mulVec_eq (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (i : Fin n) :
    (projPerp M *ᵥ v) i = (M *ᵥ v) i - (fun j => (n : ℝ)⁻¹ * ∑ k, M k j) ⬝ᵥ v := by
  simp only [projPerp, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul,
    Finset.sum_sub_distrib]

/-- A matrix outside `𝒢` has a nonzero projection onto `𝒢^⊥`. -/
theorem projPerp_ne_zero {M : Matrix (Fin n) (Fin n) ℝ} (hM : ¬ IsGauge M) : projPerp M ≠ 0 := by
  intro h0
  apply hM
  refine ⟨fun j => (n : ℝ)⁻¹ * ∑ k, M k j, fun i j => ?_⟩
  have := congrFun (congrFun h0 i) j
  simp only [projPerp, Matrix.of_apply, Matrix.zero_apply] at this
  show M i j = (n : ℝ)⁻¹ * ∑ k, M k j
  linarith

/-- `((α B + 𝟏 cᵀ) v)_i = α (B v)_i + cᵀ v`. -/
theorem gaugeB_mulVec (α : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (c v : Fin n → ℝ) (i : Fin n) :
    (gaugeB α B c *ᵥ v) i = α * (B *ᵥ v) i + c ⬝ᵥ v := by
  simp only [gaugeB, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A realizing matrix has vanishing compositional contrast on its `𝒢^⊥` part. -/
theorem contrast_of_realizes {M : Matrix (Fin n) (Fin n) ℝ} {F : Finset (Finset (Fin n))}
    {p : Finset (Fin n) → Fin n → ℝ} {N : Finset (Fin n) → ℝ} (h : RealizesWith M F p N) :
    ContrastVanishes F p (projPerp M) := by
  intro S hS hcard i hi
  have hconst : ∀ k ∈ S, (projPerp M *ᵥ p S) k =
      (N S)⁻¹ - (fun j => (n : ℝ)⁻¹ * ∑ k, M k j) ⬝ᵥ p S := by
    intro k hk
    rw [projPerp_mulVec_eq, (h S hS).2 k hk]
  have hc : (S.card : ℝ) ≠ 0 := by
    have : S.card ≠ 0 := by omega
    exact_mod_cast this
  unfold contrastEntry
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hconst i hi, ← mul_assoc,
    inv_mul_cancel₀ hc, one_mul, sub_self]

/-- Every subset of a composition family is nonempty. -/
theorem compFamily_nonempty {F : Finset (Finset (Fin n))} {p : Finset (Fin n) → Fin n → ℝ}
    (hp : IsCompositionFamily F p) {S : Finset (Fin n)} (hS : S ∈ F) : S.Nonempty := by
  obtain ⟨-, hsupp, hsum⟩ := hp S hS
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hzero : ∀ i, p S i = 0 := fun i => by
    by_contra h
    have := (hsupp i).1 h
    simp [hne] at this
  simp [hzero] at hsum

/-- On the support of a `B`-equilibrium, `(B x)_i = 1`. -/
theorem bEq_mulVec {B : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (hx : IsBEquilibrium B x)
    {i : Fin n} (hi : x i ≠ 0) : (B *ᵥ x) i = 1 := by
  have := hx.2 i hi
  simp only [ones, Matrix.neg_mulVec, Pi.neg_apply] at this
  linarith

/-- Multiplying by a positive scalar and dividing by a positive scalar keeps the sign. -/
theorem sign_mul_pos_div {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    SignType.sign (b * (a / c)) = SignType.sign a := by
  rw [div_eq_mul_inv, sign_mul, sign_mul, sign_pos hb, sign_pos (inv_pos.2 hc), one_mul, mul_one]

/-- Multiplying by a positive scalar keeps the sign. -/
theorem sign_pos_mul {a k : ℝ} (hk : 0 < k) : SignType.sign (k * a) = SignType.sign a := by
  rw [sign_mul, sign_pos hk, one_mul]

/-- In `SignType`, `a * s = s` with `s ≠ 0` forces `a = 1`. -/
theorem signType_mul_eq_self {a s : SignType} (h : a * s = s) (hs : s ≠ 0) : a = 1 := by
  revert h hs
  cases a <;> cases s <;> decide

/-- A `2 × 2` symmetric matrix with positive leading entry and determinant is positive definite. -/
theorem posDef_fin_two (a b d : ℝ) (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · unfold Matrix.IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro x hx
    have hq : star x ⬝ᵥ (!![a, b; b, d] *ᵥ x) = a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hq]
    have key : a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2) =
        (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * x 1 ^ 2 := by ring
    by_cases hy : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i <;> simp [h0, hy]
      rw [hy]
      have : 0 < x 0 ^ 2 := by positivity
      nlinarith
    · have h1 : 0 < x 1 ^ 2 := by positivity
      have h2 : 0 < (a * d - b ^ 2) * x 1 ^ 2 := mul_pos hdet h1
      nlinarith [sq_nonneg (a * x 0 + b * x 1)]

/-! ## §1.3 setup -/

theorem setup_normalized_proof (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hr : ∀ i, r i ≠ 0)
    (x : Fin n → ℝ) :
    (IsEquilibrium r A x ↔ IsBEquilibrium (normalized r A) x) ∧
      ∀ l, growth r A x l / r l = 1 - (normalized r A *ᵥ x) l := by
  have key : ∀ i, (normalized r A *ᵥ x) i = -(r i)⁻¹ * (A *ᵥ x) i := by
    intro i
    simp only [normalized, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hiff : ∀ i, (r i + (A *ᵥ x) i = 0 ↔ ones n i + ((-normalized r A) *ᵥ x) i = 0) := by
    intro i
    rw [Matrix.neg_mulVec, Pi.neg_apply, key]
    have e : ones n i + -(-(r i)⁻¹ * (A *ᵥ x) i) = (r i)⁻¹ * (r i + (A *ᵥ x) i) := by
      rw [mul_add, inv_mul_cancel₀ (hr i)]
      simp only [ones]
      ring
    rw [e, mul_eq_zero, or_iff_right (inv_ne_zero (hr i))]
  refine ⟨?_, fun l => ?_⟩
  · unfold IsBEquilibrium IsEquilibrium
    exact and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun _ => hiff i
  · rw [key]
    unfold growth
    rw [add_div, div_self (hr l)]
    ring

theorem setup_projection_proof (B : Matrix (Fin n) (Fin n) ℝ) :
    InGaugePerp (projPerp B) ∧ IsGauge (B - projPerp B) ∧
      ∀ Δ : Matrix (Fin n) (Fin n) ℝ,
        InGaugePerp Δ ↔ ∀ M : Matrix (Fin n) (Fin n) ℝ, IsGauge M → ∑ i, ∑ j, M i j * Δ i j = 0 := by
  refine ⟨projPerp_colsum B, ⟨fun j => (n : ℝ)⁻¹ * ∑ k, B k j, fun i j => ?_⟩,
    fun Δ => ⟨?_, ?_⟩⟩
  · simp [projPerp]
  · rintro hΔ M ⟨c, hc⟩
    have hΔ' : ∀ j, ∑ i, Δ i j = 0 := hΔ
    simp only [hc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hΔ', mul_zero, Finset.sum_const_zero]
  · intro h j
    have := h (Matrix.of fun _ k => if k = j then 1 else 0)
      ⟨fun k => if k = j then 1 else 0, fun _ _ => rfl⟩
    simpa using this

/-! ## Theorem 2.3 -/

theorem thm_2_3_1_converse_proof (B : Matrix (Fin n) (Fin n) ℝ) (hB : ¬ IsGauge B)
    (F : Finset (Finset (Fin n))) (p : Finset (Fin n) → Fin n → ℝ) (hp : IsCompositionFamily F p)
    (N : Finset (Fin n) → ℝ) (hN : RealizesWith B F p N) (hker : KernelIsLine F p)
    (Bt : Matrix (Fin n) (Fin n) ℝ) (hBt : ¬ IsGauge Bt) :
    (∃ Nt, RealizesWith Bt F p Nt) ↔
      ∃ α : ℝ, ∃ c : Fin n → ℝ, α ≠ 0 ∧ Bt = gaugeB α B c ∧ ∀ S ∈ F, 0 < α / N S + c ⬝ᵥ p S := by
  constructor
  · rintro ⟨Nt, hNt⟩
    obtain ⟨Δ₀, -, hiff⟩ := hker
    obtain ⟨t, ht⟩ := (hiff (projPerp B)).1 ⟨projPerp_colsum B, contrast_of_realizes hN⟩
    obtain ⟨t', ht'⟩ := (hiff (projPerp Bt)).1 ⟨projPerp_colsum Bt, contrast_of_realizes hNt⟩
    have htne : t ≠ 0 := by
      rintro rfl
      exact projPerp_ne_zero hB (by simpa using ht)
    have ht'ne : t' ≠ 0 := by
      rintro rfl
      exact projPerp_ne_zero hBt (by simpa using ht')
    have hdiv : t' / t * t = t' := div_mul_cancel₀ t' htne
    have hBt_eq : Bt = gaugeB (t' / t) B
        (fun j => (n : ℝ)⁻¹ * ∑ k, Bt k j - t' / t * ((n : ℝ)⁻¹ * ∑ k, B k j)) := by
      ext i j
      have h1 := congrFun (congrFun ht i) j
      have h2 := congrFun (congrFun ht' i) j
      simp only [projPerp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2
      simp only [gaugeB, Matrix.of_apply]
      linear_combination h2 - (t' / t) * h1 - (Δ₀ i j) * hdiv
    refine ⟨t' / t, _, div_ne_zero ht'ne htne, hBt_eq, fun S hS => ?_⟩
    obtain ⟨i, hi⟩ := compFamily_nonempty hp hS
    obtain ⟨hNtpos, hNteq⟩ := hNt S hS
    have := hNteq i hi
    rw [hBt_eq, gaugeB_mulVec, (hN S hS).2 i hi] at this
    rw [div_eq_mul_inv (t' / t) (N S), this]
    exact inv_pos.2 hNtpos
  · rintro ⟨α, c, -, rfl, hpos⟩
    refine ⟨fun S => (α / N S + c ⬝ᵥ p S)⁻¹, fun S hS => ⟨inv_pos.2 (hpos S hS), fun i hi => ?_⟩⟩
    show (gaugeB α B c *ᵥ p S) i = ((α / N S + c ⬝ᵥ p S)⁻¹)⁻¹
    rw [inv_inv, gaugeB_mulVec, (hN S hS).2 i hi, div_eq_mul_inv]

theorem thm_2_3_unique_proof (B : Matrix (Fin n) (Fin n) ℝ) (hB : ¬ IsGauge B) (α α' : ℝ)
    (c c' : Fin n → ℝ) (h : gaugeB α B c = gaugeB α' B c') : α = α' ∧ c = c' := by
  have hij : ∀ i j, α * B i j + c j = α' * B i j + c' j := fun i j => by
    have := congrFun (congrFun h i) j
    simpa [gaugeB] using this
  have hαα : α = α' := by
    by_contra hne
    apply hB
    have hsub : α - α' ≠ 0 := sub_ne_zero.2 hne
    refine ⟨fun j => (c' j - c j) / (α - α'), fun i j => ?_⟩
    show B i j = (c' j - c j) / (α - α')
    rw [eq_div_iff hsub]
    linear_combination hij i j
  refine ⟨hαα, funext fun j => ?_⟩
  have := hij j j
  rw [hαα] at this
  linarith

theorem thm_2_3_2a_sign_proof (B : Matrix (Fin n) (Fin n) ℝ) (F : Finset (Finset (Fin n)))
    (p : Finset (Fin n) → Fin n → ℝ) (hp : IsCompositionFamily F p) (N : Finset (Fin n) → ℝ)
    (hN : RealizesWith B F p N) (α : ℝ) (c : Fin n → ℝ) (Nt : Finset (Fin n) → ℝ)
    (hNt : RealizesWith (gaugeB α B c) F p Nt) (S : Finset (Fin n)) (hS : S ∈ F) (l : Fin n)
    (hsign : SignType.sign (1 - Nt S * (gaugeB α B c *ᵥ p S) l) =
      SignType.sign (1 - N S * (B *ᵥ p S) l))
    (hne : SignType.sign (1 - N S * (B *ᵥ p S) l) ≠ 0) : 0 < α := by
  obtain ⟨i, hi⟩ := compFamily_nonempty hp hS
  obtain ⟨hNpos, hNeq⟩ := hN S hS
  obtain ⟨hNtpos, hNteq⟩ := hNt S hS
  have hci : α * (N S)⁻¹ + c ⬝ᵥ p S = (Nt S)⁻¹ := by
    rw [← hNteq i hi, gaugeB_mulVec, hNeq i hi]
  have hNt1 : Nt S * (Nt S)⁻¹ = 1 := mul_inv_cancel₀ hNtpos.ne'
  have hN1 : N S * (N S)⁻¹ = 1 := mul_inv_cancel₀ hNpos.ne'
  have hkey : 1 - Nt S * (gaugeB α B c *ᵥ p S) l =
      (Nt S * α * (N S)⁻¹) * (1 - N S * (B *ᵥ p S) l) := by
    rw [gaugeB_mulVec]
    linear_combination (-(Nt S)) * hci - hNt1 + (Nt S * α * (B *ᵥ p S) l) * hN1
  rw [hkey, sign_mul] at hsign
  have hs1 := sign_eq_one_iff.1 (signType_mul_eq_self hsign hne)
  by_contra hα
  have hα' : α ≤ 0 := not_lt.1 hα
  nlinarith [mul_pos hNtpos (inv_pos.2 hNpos)]

/-! ## Remark 2.4 examples -/

theorem rem_2_4_rank_one_proof :
    IsGauge (allOnes 2) ∧ projPerp (allOnes 2) = 0 ∧
      IsCompositionFamily {Finset.univ} (fun _ => ![1 / 2, 1 / 2]) ∧
      RealizesWith (allOnes 2) {Finset.univ} (fun _ => ![1 / 2, 1 / 2]) (fun _ => 1) ∧
      KernelIsLine {Finset.univ} (fun _ => ![(1 : ℝ) / 2, 1 / 2]) ∧
      ¬ IsGauge (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      RealizesWith 1 {Finset.univ} (fun _ => ![1 / 2, 1 / 2]) (fun _ => 2) ∧
      ∀ (α : ℝ) (c : Fin 2 → ℝ), (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ gaugeB α (allOnes 2) c := by
  refine ⟨⟨fun _ => 1, fun _ _ => rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    norm_num [projPerp, allOnes]
  · intro S hS
    rw [Finset.mem_singleton] at hS
    subst hS
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
  · intro S hS
    refine ⟨one_pos, fun i _ => ?_⟩
    norm_num [allOnes, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨!![1, -1; -1, 1], ?_, fun Δ => ⟨?_, ?_⟩⟩
    · intro h
      have := congrFun (congrFun h 0) 0
      simp at this
    · rintro ⟨hperp, hcon⟩
      have hp0 := hperp 0
      have hp1 := hperp 1
      have hc0 := hcon Finset.univ (Finset.mem_singleton_self _) (by simp) 0 (Finset.mem_univ _)
      simp [Fin.sum_univ_two] at hp0 hp1
      simp [contrastEntry, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hc0
      refine ⟨Δ 0 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> linarith
    · rintro ⟨t, rfl⟩
      refine ⟨fun j => ?_, fun S hS hS2 i hi => ?_⟩
      · fin_cases j <;> simp [Fin.sum_univ_two]
      · rw [Finset.mem_singleton] at hS
        subst hS
        clear hS2 hi
        fin_cases i <;> simp [contrastEntry, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rintro ⟨c, hc⟩
    have h1 := hc 0 0
    have h2 := hc 1 0
    simp at h1 h2
    linarith
  · intro S hS
    refine ⟨two_pos, fun i hi => ?_⟩
    clear hi
    rw [Matrix.one_mulVec]
    fin_cases i <;> norm_num
  · intro α c h
    have h1 := congrFun (congrFun h 0) 0
    have h2 := congrFun (congrFun h 1) 0
    simp [gaugeB, allOnes] at h1 h2
    linarith

/-- The first Volterra–Goh LMI matrix of Remark 2.4. -/
theorem rem_2_4_lmi1 :
    diagonal ![1, 5] * !![(1 : ℝ), 2; 0, 1] + (!![(1 : ℝ), 2; 0, 1])ᵀ * diagonal ![1, 5] =
      !![2, 2; 2, 10] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- The second Volterra–Goh LMI matrix of Remark 2.4. -/
theorem rem_2_4_lmi2 :
    diagonal ![3, 1] * !![(2 : ℝ), 1 / 2; 3, 3 / 2] +
        (!![(2 : ℝ), 1 / 2; 3, 3 / 2])ᵀ * diagonal ![3, 1] = !![12, 9 / 2; 9 / 2, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem rem_2_4_odd_example_proof :
    gaugeB (-1) !![1, 2; 0, 1] ![3, 5 / 2] = !![2, 1 / 2; 3, 3 / 2] ∧
      (diagonal ![1, 5] * !![(1 : ℝ), 2; 0, 1] + (!![(1 : ℝ), 2; 0, 1])ᵀ * diagonal ![1, 5]).PosDef ∧
      (diagonal ![3, 1] * !![(2 : ℝ), 1 / 2; 3, 3 / 2] +
        (!![(2 : ℝ), 1 / 2; 3, 3 / 2])ᵀ * diagonal ![3, 1]).PosDef ∧
      ¬ Coexisting !![(1 : ℝ), 2; 0, 1] Finset.univ ∧
      ¬ Coexisting !![(2 : ℝ), 1 / 2; 3, 3 / 2] Finset.univ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [gaugeB] <;> norm_num
  · rw [rem_2_4_lmi1]
    exact posDef_fin_two 2 2 10 (by norm_num) (by norm_num)
  · rw [rem_2_4_lmi2]
    exact posDef_fin_two 12 (9 / 2) 3 (by norm_num) (by norm_num)
  · rintro ⟨x, ⟨-, hx⟩, hpos⟩
    have h0 : 0 < x 0 := (hpos 0).2 (Finset.mem_univ _)
    have h1 : 0 < x 1 := (hpos 1).2 (Finset.mem_univ _)
    have e0 := hx 0 h0.ne'
    have e1 := hx 1 h1.ne'
    simp [ones, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    linarith
  · rintro ⟨x, ⟨-, hx⟩, hpos⟩
    have h0 : 0 < x 0 := (hpos 0).2 (Finset.mem_univ _)
    have h1 : 0 < x 1 := (hpos 1).2 (Finset.mem_univ _)
    have e0 := hx 0 h0.ne'
    have e1 := hx 1 h1.ne'
    simp [ones, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    linarith

/-! ## Theorem 3.1 example -/

theorem thm_3_1_noflip_example_proof (α : ℝ) (hα : 0 < α) :
    monoRay !![(1 : ℝ), 2; 2, 1] α 0 1 = 1 + α ∧ monoRay !![(1 : ℝ), 2; 2, 1] α 1 0 = 1 + α ∧
      0 < 1 + α := by
  refine ⟨?_, ?_, by linarith⟩
  · simp [monoRay, gaugeB]
    try ring
  · simp [monoRay, gaugeB]
    try ring

/-! ## Theorem 3.2 and Remark 3.3 -/

theorem thm_3_2_spikein_measurement_proof (S : Finset (Fin n)) (w x : Fin n → ℝ)
    (hsupp : ∀ j, x j ≠ 0 → j ∈ S) (wsp xsp κ : ℝ) (hwsp : 0 < wsp) (hxsp : 0 < xsp) (hκ : 0 < κ)
    (R : Fin n → ℝ) (Rsp : ℝ) (hR : ∀ j, R j = κ * w j * x j) (hRsp : Rsp = κ * wsp * xsp) :
    xsp * (∑ j ∈ S, R j) / Rsp = obsBiomass w x / wsp := by
  have hsum : ∑ j ∈ S, R j = κ * obsBiomass w x := by
    rw [Finset.sum_subset (f := R) (Finset.subset_univ S) fun j _ hj => ?_]
    · unfold obsBiomass
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hR]; ring
    · have : x j = 0 := by
        by_contra h
        exact hj (hsupp j h)
      rw [hR, this, mul_zero]
  rw [hsum, hRsp, div_eq_div_iff (mul_pos (mul_pos hκ hwsp) hxsp).ne' hwsp.ne']
  ring

/-- Row `a` of `Q θ` for a matrix of the shape of `Q_ℳ`. -/
theorem mulVec_theta_aux {m : ℕ} (P : Fin m → Fin n → ℝ) (δ : Fin m → ℝ) (c : Fin n → ℝ) (α : ℝ)
    (a : Fin m) :
    ((Matrix.of fun a col => Sum.elim (fun j => P a j) (fun _ => δ a) col :
        Matrix (Fin m) (Fin n ⊕ Unit) ℝ) *ᵥ theta c α) a = P a ⬝ᵥ c + δ a * α := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, theta]

/-- Row `a` of `Q_ℳ θ`: `p_aᵀ c̃ + δ̄_a α̃`. -/
theorem designQ_mulVec_theta {m : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ) (S : Fin m → Finset (Fin n))
    (P : Fin m → Fin n → ℝ) (c : Fin n → ℝ) (α : ℝ) (a : Fin m) :
    (designQ Δ S P *ᵥ theta c α) a =
      P a ⬝ᵥ c + ((S a).card : ℝ)⁻¹ * (∑ i ∈ S a, (Δ *ᵥ P a) i) * α :=
  mulVec_theta_aux P (fun a => ((S a).card : ℝ)⁻¹ * ∑ i ∈ S a, (Δ *ᵥ P a) i) c α a

/-- `(w_sp B W⁻¹ p^obs)_i = w_sp N_obs⁻¹ (B x)_i`. -/
theorem biasMatrix_mulVec_obsComposition (B : Matrix (Fin n) (Fin n) ℝ) (w x : Fin n → ℝ) (hw : ∀ j, 0 < w j)
    (wsp : ℝ) (i : Fin n) :
    ((wsp • biasMatrix B w) *ᵥ obsComposition w x) i =
      wsp * (obsBiomass w x)⁻¹ * (B *ᵥ x) i := by
  simp only [Matrix.mulVec, dotProduct, biasMatrix, obsComposition, composition, obsBiomass,
    Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := mul_inv_cancel₀ (hw j).ne'
  rw [div_eq_mul_inv]
  linear_combination (wsp * B i j * (∑ k, w k * x k)⁻¹ * x j) * h

theorem thm_3_2_1_calibration_proof {m : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) (wsp : ℝ) (hwsp : 0 < wsp)
    (Δ : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hΔ : projPerp (biasMatrix (normalized r A) w) = κ • Δ)
    (S : Fin m → Finset (Fin n)) (x : Fin m → Fin n → ℝ)
    (hx : ∀ a, IsBEquilibrium (normalized r A) (x a)) (hS : ∀ a i, 0 < x a i ↔ i ∈ S a)
    (hne : ∀ a, (S a).Nonempty) :
    ∃ α : ℝ, 0 < α ∧ ∃ c : Fin n → ℝ,
      wsp • biasMatrix (normalized r A) w = gaugeB α Δ c ∧
      designQ Δ S (fun a => obsComposition w (x a)) *ᵥ theta c α =
        (fun a => wsp / obsBiomass w (x a)) ∧
      ∀ i j, SignType.sign ((wsp • biasMatrix (normalized r A) w) i j) =
          SignType.sign (normalized r A i j) ∧
        SignType.sign (normalized r A i j) = -SignType.sign (A i j) := by
  have hdec : wsp • biasMatrix (normalized r A) w = gaugeB (wsp * κ) Δ
      (wsp • fun j => (n : ℝ)⁻¹ * ∑ k, biasMatrix (normalized r A) w k j) := by
    ext i j
    have h1 := congrFun (congrFun hΔ i) j
    simp only [projPerp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at h1
    simp only [gaugeB, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply]
    linear_combination wsp * h1
  refine ⟨wsp * κ, mul_pos hwsp hκ, _, hdec, ?_, fun i j => ⟨?_, ?_⟩⟩
  · funext a
    set c : Fin n → ℝ := wsp • fun j => (n : ℝ)⁻¹ * ∑ k, biasMatrix (normalized r A) w k j
      with hc
    set P : Fin n → ℝ := obsComposition w (x a) with hP
    have hcard : ((S a).card : ℝ) ≠ 0 := by exact_mod_cast (hne a).card_pos.ne'
    have hrow : ∀ i ∈ S a, (Δ *ᵥ P) i * (wsp * κ) =
        wsp * (obsBiomass w (x a))⁻¹ * 1 - c ⬝ᵥ P := by
      intro i hi
      have hxi : x a i ≠ 0 := ((hS a i).2 hi).ne'
      have e := gaugeB_mulVec (wsp * κ) Δ c P i
      rw [← hdec, hP, biasMatrix_mulVec_obsComposition _ _ _ hw, bEq_mulVec (hx a) hxi] at e
      rw [← hP] at e
      linear_combination -e
    have hsum : (∑ i ∈ S a, (Δ *ᵥ P) i) * (wsp * κ) =
        (S a).card * (wsp * (obsBiomass w (x a))⁻¹ * 1 - c ⬝ᵥ P) := by
      rw [Finset.sum_mul, Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
    have hc1 : ((S a).card : ℝ)⁻¹ * (S a).card = 1 := inv_mul_cancel₀ hcard
    have hcomm : P ⬝ᵥ c = c ⬝ᵥ P := dotProduct_comm P c
    show (designQ Δ S (fun a => obsComposition w (x a)) *ᵥ theta c (wsp * κ)) a =
      wsp / obsBiomass w (x a)
    rw [designQ_mulVec_theta]
    show P ⬝ᵥ c + ((S a).card : ℝ)⁻¹ * (∑ i ∈ S a, (Δ *ᵥ P) i) * (wsp * κ) =
      wsp / obsBiomass w (x a)
    linear_combination ((S a).card : ℝ)⁻¹ * hsum +
      (wsp * (obsBiomass w (x a))⁻¹ * 1 - c ⬝ᵥ P) * hc1 + hcomm
  · simp only [Matrix.smul_apply, smul_eq_mul, biasMatrix, Matrix.of_apply]
    exact sign_mul_pos_div hwsp (hw j)
  · have hBij : normalized r A i j = -A i j * (r i)⁻¹ := by
      simp only [normalized, Matrix.of_apply, div_eq_mul_inv]
    rw [hBij, sign_mul, Left.sign_neg, sign_pos (inv_pos.2 (hr i)), mul_one]

theorem thm_3_2_1_rates_proof (r : Fin n → ℝ) (hr : ∀ i, r i ≠ 0) (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) :
    normalized (gaugeR s r) (Matrix.of fun i j => s i * A i j) = normalized r A ∧
      ∀ x, IsEquilibrium (gaugeR s r) (Matrix.of fun i j => s i * A i j) x ↔
        IsEquilibrium r A x := by
  have hs0 : ∀ i, s i ≠ 0 := fun i => (hs i).ne'
  constructor
  · ext i j
    simp only [normalized, gaugeR, Matrix.of_apply]
    rw [div_eq_div_iff (mul_ne_zero (hs0 i) (hr i)) (hr i)]
    ring
  · intro x
    have key : ∀ i, gaugeR s r i + ((Matrix.of fun i j => s i * A i j) *ᵥ x) i =
        s i * (r i + (A *ᵥ x) i) := by
      intro i
      simp only [gaugeR, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_add, Finset.mul_sum,
        mul_assoc]
    unfold IsEquilibrium
    simp only [key, mul_eq_zero, hs0, false_or]

theorem rem_3_3_obligate_sign_proof (r : Fin n → ℝ) (hr : ∀ i, r i ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) (wsp : ℝ) (hwsp : 0 < wsp)
    (i j : Fin n) :
    SignType.sign (A i j) =
      -SignType.sign (r i) * SignType.sign ((wsp • biasMatrix (normalized r A) w) i j) := by
  have e : (wsp • biasMatrix (normalized r A) w) i j = wsp * (-A i j / r i / w j) := by
    simp only [Matrix.smul_apply, smul_eq_mul, biasMatrix, normalized, Matrix.of_apply]
  rw [e]
  rcases (hr i).lt_or_gt with h | h
  · have e2 : wsp * (-A i j / r i / w j) = (wsp * (-r i)⁻¹ * (w j)⁻¹) * A i j := by
      ring
    have hk : 0 < wsp * (-r i)⁻¹ * (w j)⁻¹ :=
      mul_pos (mul_pos hwsp (inv_pos.2 (neg_pos.2 h))) (inv_pos.2 (hw j))
    rw [e2, sign_pos_mul hk, sign_neg h]
    generalize SignType.sign (A i j) = sA
    cases sA <;> decide
  · have e2 : wsp * (-A i j / r i / w j) = (wsp * (r i)⁻¹ * (w j)⁻¹) * -A i j := by
      ring
    have hk : 0 < wsp * (r i)⁻¹ * (w j)⁻¹ :=
      mul_pos (mul_pos hwsp (inv_pos.2 h)) (inv_pos.2 (hw j))
    rw [e2, sign_pos_mul hk, sign_pos h, Left.sign_neg]
    generalize SignType.sign (A i j) = sA
    cases sA <;> decide

end SimplexGauge
