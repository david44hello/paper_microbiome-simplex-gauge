-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SimplexGauge.Defs.Basic
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# §4 proofs: measurement-bias invariance and pairwise-incompatibility certificates

Proofs of Theorems 4.1 (residual and diagonal counterexample), 4.2 (bias invariance, held-out
prediction, sign preservation) and 4.3 (adjoint identity, weak-duality certificate, feasibility,
Hölder margin, independence of the column-mean-dominance cone).
-/

@[expose] public section

namespace SimplexGauge

open Matrix

variable {n : ℕ}

/-! ## Theorem 4.1 -/

theorem thm_4_1_residual_proof (z u v : ℝ) (hz : 0 < z) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : 0 < u + v) :
    (2 / (2 * z + u) + 2 / (2 * z + v) - 1 / z) - 3 / (3 * z + u + v) =
        -(u * v * (u + v) + 6 * u * v * z + 2 * (u + v) * z ^ 2) /
          (z * (2 * z + u) * (2 * z + v) * (3 * z + u + v)) ∧
      (2 / (2 * z + u) + 2 / (2 * z + v) - 1 / z) - 3 / (3 * z + u + v) < 0 := by
  have h1 : 0 < 2 * z + u := by linarith
  have h2 : 0 < 2 * z + v := by linarith
  have h3 : 0 < 3 * z + u + v := by linarith
  have hz' : z ≠ 0 := hz.ne'
  have h1' : 2 * z + u ≠ 0 := h1.ne'
  have h2' : 2 * z + v ≠ 0 := h2.ne'
  have h3' : 3 * z + u + v ≠ 0 := h3.ne'
  have hid : (2 / (2 * z + u) + 2 / (2 * z + v) - 1 / z) - 3 / (3 * z + u + v) =
      -(u * v * (u + v) + 6 * u * v * z + 2 * (u + v) * z ^ 2) /
        (z * (2 * z + u) * (2 * z + v) * (3 * z + u + v)) := by
    field_simp
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hnum : 0 < u * v * (u + v) + 6 * u * v * z + 2 * (u + v) * z ^ 2 := by
    have e1 : 0 ≤ u * v * (u + v) := by positivity
    have e2 : 0 ≤ 6 * u * v * z := by positivity
    have e3 : 0 < 2 * (u + v) * z ^ 2 := by positivity
    linarith
  have hden : 0 < z * (2 * z + u) * (2 * z + v) * (3 * z + u + v) := by positivity
  exact div_neg_of_neg_of_pos (by linarith) hden

/-- On the diagonal equilibrium `x_k(S) = 1/w_k` (`k ∈ S`), the naive abundances are
`γ(S) 𝟏_S` with `γ(S) = (∑_{k ∈ S} β_k / w_k) / |S|`. -/
lemma naive_diag (w β : Fin n → ℝ) (hw : ∀ k, 0 < w k) (S : Finset (Fin n)) :
    naiveAbundance w β (fun k => if k ∈ S then (w k)⁻¹ else 0) =
      fun j => (∑ k ∈ S, β k / w k) * ((S.card : ℝ)⁻¹ * (if j ∈ S then 1 else 0)) := by
  funext j
  have h1 : ∀ k, w k * (if k ∈ S then (w k)⁻¹ else 0) = if k ∈ S then 1 else 0 := by
    intro k
    split_ifs
    · exact mul_inv_cancel₀ (hw k).ne'
    · exact mul_zero _
  have h2 : ∀ k, β k * (if k ∈ S then (w k)⁻¹ else 0) = if k ∈ S then β k / w k else 0 := by
    intro k
    split_ifs
    · exact (div_eq_mul_inv _ _).symm
    · exact mul_zero _
  simp only [naiveAbundance, obsComposition, composition, Pi.smul_apply, smul_eq_mul, h1, h2,
    Finset.sum_ite_mem_eq, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma sum_mul_ind (Bh : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) (i : Fin n) (C : ℝ) :
    ∑ j, Bh i j * (C * ((S.card : ℝ)⁻¹ * (if j ∈ S then 1 else 0))) =
      C / S.card * ∑ j ∈ S, Bh i j := by
  rw [div_eq_mul_inv, Finset.mul_sum, ← Finset.sum_ite_mem_eq S]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

lemma mulVec_naive_diag (Bh : Matrix (Fin n) (Fin n) ℝ) (w β : Fin n → ℝ) (hw : ∀ k, 0 < w k)
    (S : Finset (Fin n)) (i : Fin n) :
    (Bh *ᵥ naiveAbundance w β (fun k => if k ∈ S then (w k)⁻¹ else 0)) i =
      (∑ k ∈ S, β k / w k) / S.card * ∑ j ∈ S, Bh i j := by
  rw [naive_diag w β hw S]
  exact sum_mul_ind Bh S i _

/-- Row `i` of a pairwise fit on `{i}`, `{i,j}`, `{i,k}`, `{i,j,k}` with `ρ_i` minimal and `ρ` not
constant on the triple is impossible (the residual of Theorem 4.1 is negative). -/
lemma row_contra (Bh : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin n → ℝ) (i j k : Fin n) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (hzi : 0 < ρ i) (hj : ρ i ≤ ρ j) (hk : ρ i ≤ ρ k)
    (hne : ρ i < ρ j ∨ ρ i < ρ k)
    (heq : ∀ S : Finset (Fin n), i ∈ S → (∑ l ∈ S, ρ l) / S.card * ∑ l ∈ S, Bh i l = 1) :
    False := by
  have huv : 0 < (ρ j - ρ i) + (ρ k - ρ i) := by rcases hne with h | h <;> linarith
  obtain ⟨-, hneg⟩ := thm_4_1_residual_proof (ρ i) (ρ j - ρ i) (ρ k - ρ i) hzi
    (sub_nonneg.2 hj) (sub_nonneg.2 hk) huv
  have e1 : 2 * ρ i + (ρ j - ρ i) = ρ i + ρ j := by ring
  have e2 : 2 * ρ i + (ρ k - ρ i) = ρ i + ρ k := by ring
  have e3 : 3 * ρ i + (ρ j - ρ i) + (ρ k - ρ i) = ρ i + (ρ j + ρ k) := by ring
  rw [e1, e2, e3] at hneg
  have hp1 : 0 < ρ i + ρ j := by linarith
  have hp2 : 0 < ρ i + ρ k := by linarith
  have hp3 : 0 < ρ i + (ρ j + ρ k) := by linarith
  have hjk' : i ∉ ({j, k} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hij, hik⟩
  have q1 := heq {i} (Finset.mem_singleton_self i)
  have q2 := heq {i, j} (Finset.mem_insert_self i _)
  have q3 := heq {i, k} (Finset.mem_insert_self i _)
  have q4 := heq {i, j, k} (Finset.mem_insert_self i _)
  rw [Finset.sum_singleton, Finset.sum_singleton, Finset.card_singleton] at q1
  rw [Finset.sum_pair hij, Finset.sum_pair hij, Finset.card_pair hij] at q2
  rw [Finset.sum_pair hik, Finset.sum_pair hik, Finset.card_pair hik] at q3
  rw [Finset.sum_insert hjk', Finset.sum_insert hjk', Finset.card_insert_of_notMem hjk',
    Finset.sum_pair hjk, Finset.sum_pair hjk, Finset.card_pair hjk] at q4
  push_cast at q1 q2 q3 q4
  have s1 : 1 / ρ i = Bh i i := by
    rw [div_eq_iff hzi.ne']
    linear_combination -q1
  have s2 : 2 / (ρ i + ρ j) = Bh i i + Bh i j := by
    rw [div_eq_iff hp1.ne']
    linear_combination -2 * q2
  have s3 : 2 / (ρ i + ρ k) = Bh i i + Bh i k := by
    rw [div_eq_iff hp2.ne']
    linear_combination -2 * q3
  have s4 : 3 / (ρ i + (ρ j + ρ k)) = Bh i i + (Bh i j + Bh i k) := by
    rw [div_eq_iff hp3.ne']
    linear_combination -3 * q4
  rw [s1, s2, s3, s4] at hneg
  linarith

lemma row_contra' (Bh : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin n → ℝ) (i j k : Fin n) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (hzi : 0 < ρ i) (hmin : ∀ m, ρ i ≤ ρ m)
    (hcover : ∀ m, m = i ∨ m = j ∨ m = k) (hρ : ∃ a b, ρ a ≠ ρ b)
    (heq : ∀ S : Finset (Fin n), i ∈ S → (∑ l ∈ S, ρ l) / S.card * ∑ l ∈ S, Bh i l = 1) :
    False := by
  refine row_contra Bh ρ i j k hij hik hjk hzi (hmin j) (hmin k) ?_ heq
  by_contra hcon
  push Not at hcon
  have hall : ∀ m, ρ m = ρ i := by
    intro m
    rcases hcover m with h | h | h
    · rw [h]
    · rw [h]; exact le_antisymm hcon.1 (hmin _)
    · rw [h]; exact le_antisymm hcon.2 (hmin _)
  obtain ⟨a, b, hab⟩ := hρ
  exact hab (by rw [hall a, hall b])

theorem thm_4_1_diagonal_proof (w β : Fin 3 → ℝ) (hw : ∀ k, 0 < w k) (hβ : ∀ k, 0 < β k)
    (hρ : ∃ k l, β k / w k ≠ β l / w l) :
    (∀ S : Finset (Fin 3),
      IsBEquilibrium (diagonal w) (fun k => if k ∈ S then (w k)⁻¹ else 0)) ∧
      ¬ ∃ Bh : Matrix (Fin 3) (Fin 3) ℝ, ∀ S : Finset (Fin 3), S.Nonempty → ∀ i ∈ S,
        (Bh *ᵥ naiveAbundance w β (fun k => if k ∈ S then (w k)⁻¹ else 0)) i = 1 := by
  refine ⟨fun S => ⟨fun k => ?_, fun k hk => ?_⟩, ?_⟩
  · dsimp only
    split_ifs
    · exact (inv_pos.2 (hw k)).le
    · exact le_refl 0
  · by_cases h : k ∈ S
    · simp only [ones, Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec_diagonal, ite_eq_left h,
        mul_inv_cancel₀ (hw k).ne']
      ring
    · simp only [ite_eq_right h] at hk
      exact absurd rfl hk
  · rintro ⟨Bh, hBh⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun k => β k / w k)
      Finset.univ_nonempty
    have hmin : ∀ m, β i / w i ≤ β m / w m := fun m => hi m (Finset.mem_univ m)
    have hzi : 0 < β i / w i := div_pos (hβ i) (hw i)
    have heq : ∀ S : Finset (Fin 3), i ∈ S →
        (∑ l ∈ S, β l / w l) / S.card * ∑ l ∈ S, Bh i l = 1 := by
      intro S hiS
      have := hBh S ⟨i, hiS⟩ i hiS
      rwa [mulVec_naive_diag Bh w β hw S i] at this
    fin_cases i
    · exact row_contra' Bh (fun k => β k / w k) 0 1 2 (by decide) (by decide) (by decide) hzi
        hmin (by intro m; fin_cases m <;> simp) hρ heq
    · exact row_contra' Bh (fun k => β k / w k) 1 0 2 (by decide) (by decide) (by decide) hzi
        hmin (by intro m; fin_cases m <;> simp) hρ heq
    · exact row_contra' Bh (fun k => β k / w k) 2 0 1 (by decide) (by decide) (by decide) hzi
        hmin (by intro m; fin_cases m <;> simp) hρ heq

/-! ## Theorem 4.2 -/

lemma bias_mulVec_obs (B : Matrix (Fin n) (Fin n) ℝ) (w x : Fin n → ℝ) (hw : ∀ j, 0 < w j)
    (i : Fin n) :
    (biasMatrix B w *ᵥ obsComposition w x) i = (obsBiomass w x)⁻¹ * (B *ᵥ x) i := by
  simp only [biasMatrix, obsComposition, composition, obsBiomass, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_eq_mul_inv]
  have h := mul_inv_cancel₀ (hw j).ne'
  calc B i j * (w j)⁻¹ * ((∑ k, w k * x k)⁻¹ * (w j * x j))
      = (∑ k, w k * x k)⁻¹ * (B i j * x j) * (w j * (w j)⁻¹) := by ring
    _ = (∑ k, w k * x k)⁻¹ * (B i j * x j) := by rw [h, mul_one]

lemma Bx_eq_one {B : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (hx : IsBEquilibrium B x) {i : Fin n}
    (hi : x i ≠ 0) : (B *ᵥ x) i = 1 := by
  have h := hx.2 i hi
  simp only [ones, Matrix.neg_mulVec, Pi.neg_apply] at h
  linarith

lemma projPerp_mulVec (M : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) (i : Fin n) :
    (projPerp M *ᵥ p) i = (M *ᵥ p) i - (n : ℝ)⁻¹ * ∑ k, (M *ᵥ p) k := by
  simp only [projPerp, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul,
    Finset.sum_sub_distrib]
  congr 1
  calc ∑ j, (n : ℝ)⁻¹ * (∑ k, M k j) * p j = ∑ j, ∑ k, (n : ℝ)⁻¹ * (M k j * p j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k, ∑ j, (n : ℝ)⁻¹ * (M k j * p j) := Finset.sum_comm
    _ = (n : ℝ)⁻¹ * ∑ k, ∑ j, M k j * p j := by simp only [Finset.mul_sum]

lemma contrast_zero_of_const (M : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) (S : Finset (Fin n))
    (K : ℝ) (hcard : (S.card : ℝ) ≠ 0) (hK : ∀ i ∈ S, (M *ᵥ p) i = K) (i : Fin n) (hi : i ∈ S) :
    contrastEntry S p (projPerp M) i = 0 := by
  unfold contrastEntry
  simp only [projPerp_mulVec]
  have hc : ∀ k ∈ S, (M *ᵥ p) k - (n : ℝ)⁻¹ * ∑ l, (M *ᵥ p) l =
      K - (n : ℝ)⁻¹ * ∑ l, (M *ᵥ p) l := fun k hk => by rw [hK k hk]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hK i hi, ← mul_assoc,
    inv_mul_cancel₀ hcard, one_mul, sub_self]

lemma dot_rowdiff (Δ : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) (i k : Fin n) :
    (fun j => Δ i j - Δ k j) ⬝ᵥ p = (Δ *ᵥ p) i - (Δ *ᵥ p) k := by
  simp only [dotProduct, Matrix.mulVec, sub_mul, Finset.sum_sub_distrib]

theorem thm_4_2_1_invariance_proof (B : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (hw : ∀ j, 0 < w j) :
    (∀ x, IsBEquilibrium B x → x ≠ 0 → ∀ i, x i ≠ 0 →
      (biasMatrix B w *ᵥ obsComposition w x) i = (obsBiomass w x)⁻¹) ∧
      (∀ (F : Finset (Finset (Fin n))) (xs : Finset (Fin n) → Fin n → ℝ),
        (∀ S ∈ F, IsBEquilibrium B (xs S) ∧ ∀ i, xs S i ≠ 0 ↔ i ∈ S) →
        ContrastVanishes F (fun S => obsComposition w (xs S)) (projPerp (biasMatrix B w))) ∧
      (∀ x, IsBEquilibrium B x → ∀ i k, x i ≠ 0 → x k ≠ 0 →
        (fun j => projPerp (biasMatrix B w) i j - projPerp (biasMatrix B w) k j) ⬝ᵥ
          obsComposition w x = 0) ∧
      ∀ i j k : Fin n,
        ((fun l => projPerp (biasMatrix B w) i l - projPerp (biasMatrix B w) j l) +
          (fun l => projPerp (biasMatrix B w) j l - projPerp (biasMatrix B w) k l) +
          (fun l => projPerp (biasMatrix B w) k l - projPerp (biasMatrix B w) i l)) = 0 := by
  have hrow : ∀ x, IsBEquilibrium B x → ∀ i, x i ≠ 0 →
      (biasMatrix B w *ᵥ obsComposition w x) i = (obsBiomass w x)⁻¹ := by
    intro x hx i hi
    rw [bias_mulVec_obs B w x hw i, Bx_eq_one hx hi, mul_one]
  refine ⟨fun x hx _ i hi => hrow x hx i hi, ?_, ?_, ?_⟩
  · intro F xs hxs S hS hcard i hi
    have hc : (S.card : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ S.card := by exact_mod_cast hcard
      linarith
    exact contrast_zero_of_const (biasMatrix B w) _ S _ hc
      (fun k hk => hrow (xs S) (hxs S hS).1 k (((hxs S hS).2 k).2 hk)) i hi
  · intro x hx i k hi hk
    rw [dot_rowdiff, projPerp_mulVec, projPerp_mulVec, hrow x hx i hi, hrow x hx k hk, sub_self]
  · intro i j k
    funext l
    simp only [Pi.add_apply, Pi.zero_apply]
    ring

/-- `G_ij - G_{i₀ j} = α (M_ij - M_{i₀ j})` for `G = α Π_{𝒢^⊥}(M) + 𝟏 cᵀ`, summed against `q`. -/
lemma gauge_rowdiff_sum (M : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (c q : Fin n → ℝ)
    (S : Finset (Fin n)) (i i₀ : Fin n) :
    ∑ j ∈ S, (gaugeB α (projPerp M) c i j - gaugeB α (projPerp M) c i₀ j) * q j =
      α * (∑ j ∈ S, M i j * q j - ∑ j ∈ S, M i₀ j * q j) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [gaugeB, projPerp, Matrix.of_apply]
  ring

/-- The linear-algebra core of Theorem 4.2(2): if `M_SS` is injective, `p` solves
`M_SS p_S = N⁻¹ 𝟏_S` with `𝟏ᵀ p_S = 1`, then the simplex system has the unique solution `p_S`. -/
lemma prediction_core (M : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) (i₀ : Fin n)
    (hi₀ : i₀ ∈ S) (p q : Fin n → ℝ) (N : ℝ) (hN : N ≠ 0)
    (hinj : ∀ r : Fin n → ℝ, (∀ i ∈ S, ∑ j ∈ S, M i j * r j = 0) → ∀ j ∈ S, r j = 0)
    (hrowp : ∀ i ∈ S, ∑ j ∈ S, M i j * p j = N⁻¹) (hsump : ∑ j ∈ S, p j = 1) (α : ℝ)
    (hα : α ≠ 0) (c : Fin n → ℝ) :
    ((∀ i ∈ S, i ≠ i₀ → ∑ j ∈ S, (gaugeB α (projPerp M) c i j -
          gaugeB α (projPerp M) c i₀ j) * q j = 0) ∧ ∑ j ∈ S, q j = 1) ↔
      ∀ j ∈ S, q j = p j := by
  constructor
  · rintro ⟨hcond, hsumq⟩
    obtain ⟨K, hK⟩ : ∃ K, K = ∑ j ∈ S, M i₀ j * q j := ⟨_, rfl⟩
    have hrowq : ∀ i ∈ S, ∑ j ∈ S, M i j * q j = K := by
      intro i hi
      by_cases h : i = i₀
      · rw [h, hK]
      · have h1 := hcond i hi h
        rw [gauge_rowdiff_sum] at h1
        have h2 := (mul_eq_zero.1 h1).resolve_left hα
        rw [hK]
        linarith
    have hrowr : ∀ i ∈ S, ∑ j ∈ S, M i j * (q j - K * N * p j) = 0 := by
      intro i hi
      have e : ∑ j ∈ S, M i j * (q j - K * N * p j) =
          ∑ j ∈ S, M i j * q j - K * N * ∑ j ∈ S, M i j * p j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, hrowq i hi, hrowp i hi, mul_assoc, mul_inv_cancel₀ hN, mul_one, sub_self]
    have hr0 := hinj (fun j => q j - K * N * p j) hrowr
    have hqj : ∀ j ∈ S, q j = K * N * p j := fun j hj => sub_eq_zero.1 (hr0 j hj)
    have hKN : K * N = 1 := by
      have : ∑ j ∈ S, q j = K * N * ∑ j ∈ S, p j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hqj
      rw [hsumq, hsump, mul_one] at this
      exact this.symm
    intro j hj
    rw [hqj j hj, hKN, one_mul]
  · intro hq
    have hq' : ∀ i, ∑ j ∈ S, M i j * q j = ∑ j ∈ S, M i j * p j :=
      fun i => Finset.sum_congr rfl fun j hj => by rw [hq j hj]
    refine ⟨fun i hi _ => ?_, ?_⟩
    · rw [gauge_rowdiff_sum, hq' i, hq' i₀, hrowp i hi, hrowp i₀ hi₀, sub_self, mul_zero]
    · rw [Finset.sum_congr rfl hq]
      exact hsump

theorem thm_4_2_2_prediction_proof (B : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (hw : ∀ j, 0 < w j)
    (x : Fin n → ℝ) (hx : IsBEquilibrium B x) (S : Finset (Fin n)) (hS : ∀ i, 0 < x i ↔ i ∈ S)
    (i₀ : Fin n) (hi₀ : i₀ ∈ S) (hdet : IsUnit (block B S).det)
    (hone : ∑ i, ∑ j, (block (biasMatrix B w) S)⁻¹ i j ≠ 0) (α : ℝ) (hα : α ≠ 0)
    (c : Fin n → ℝ) (q : Fin n → ℝ) :
    ((∀ i ∈ S, i ≠ i₀ → ∑ j ∈ S, (gaugeB α (projPerp (biasMatrix B w)) c i j -
          gaugeB α (projPerp (biasMatrix B w)) c i₀ j) * q j = 0) ∧ ∑ j ∈ S, q j = 1) ↔
      ∀ j ∈ S, q j = obsComposition w x j := by
  -- `hone` is not needed: `𝟏ᵀ (B^{(w)}_SS)⁻¹ 𝟏_S = N_obs(S) ≠ 0` follows from the other hypotheses.
  clear hone
  -- support facts
  have hxS : ∀ j, j ∉ S → x j = 0 := fun j hj =>
    le_antisymm (not_lt.1 fun h => hj ((hS j).1 h)) (hx.1 j)
  have hxS' : ∀ j ∈ S, x j ≠ 0 := fun j hj => ((hS j).2 hj).ne'
  have hp : ∀ j, obsComposition w x j = (obsBiomass w x)⁻¹ * (w j * x j) := fun j => by
    simp only [obsComposition, composition, obsBiomass, Pi.smul_apply, smul_eq_mul]
  have hNpos : 0 < obsBiomass w x := by
    have hle : w i₀ * x i₀ ≤ ∑ k, w k * x k :=
      Finset.single_le_sum (f := fun k => w k * x k)
        (fun k _ => mul_nonneg (hw k).le (hx.1 k)) (Finset.mem_univ i₀)
    have : 0 < w i₀ * x i₀ := mul_pos (hw i₀) ((hS i₀).2 hi₀)
    exact lt_of_lt_of_le this hle
  have hpS : ∀ j, j ∉ S → obsComposition w x j = 0 := fun j hj => by
    rw [hp, hxS j hj, mul_zero, mul_zero]
  have hsum_full : ∀ v : Fin n → ℝ, ∑ j ∈ S, v j * obsComposition w x j =
      ∑ j, v j * obsComposition w x j := fun v =>
    Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by rw [hpS j hj, mul_zero]
  refine prediction_core (biasMatrix B w) S i₀ hi₀ (obsComposition w x) q (obsBiomass w x)
    hNpos.ne' ?_ ?_ ?_ α hα c
  · -- injectivity of `B^{(w)}_SS` from that of `B_SS`
    intro r hr j hj
    have hv : block B S *ᵥ (fun l : S => r l / w l) = 0 := by
      ext ⟨i, hi⟩
      have e : (block B S *ᵥ (fun l : S => r l / w l)) ⟨i, hi⟩ =
          ∑ l : S, B i l * (r l / w l) := rfl
      rw [e, Finset.sum_coe_sort S (fun l => B i l * (r l / w l))]
      have e2 : ∑ l ∈ S, B i l * (r l / w l) = ∑ l ∈ S, biasMatrix B w i l * r l :=
        Finset.sum_congr rfl fun l _ => by simp only [biasMatrix, Matrix.of_apply]; ring
      rw [e2, hr i hi]
      rfl
    have h0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet.ne_zero hv) ⟨j, hj⟩
    simp only [Pi.zero_apply] at h0
    rcases div_eq_zero_iff.1 h0 with h | h
    · exact h
    · exact absurd h (hw j).ne'
  · intro i hi
    have := bias_mulVec_obs B w x hw i
    rw [Bx_eq_one hx (hxS' i hi), mul_one] at this
    rw [hsum_full (fun j => biasMatrix B w i j)]
    exact this
  · have h1 : ∑ j ∈ S, obsComposition w x j = ∑ j, obsComposition w x j :=
      Finset.sum_subset (Finset.subset_univ S) fun j _ hj => hpS j hj
    rw [h1]
    simp only [hp, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hNpos.ne'

lemma sg_sign_div_pos {x y : ℝ} (hy : 0 < y) : SignType.sign (x / y) = SignType.sign x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [sign_neg h, sign_neg (div_neg_of_neg_of_pos h hy)]
  · rw [h, zero_div]
  · rw [sign_pos h, sign_pos (div_pos h hy)]

lemma sg_sign_neg (x : ℝ) : SignType.sign (-x) = -SignType.sign x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [sign_neg h, sign_pos (neg_pos.2 h)]
    rfl
  · rw [h, neg_zero, sign_zero, neg_zero]
  · rw [sign_pos h, sign_neg (neg_neg_of_pos h)]

theorem thm_4_2_3_signs_proof (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) (i j : Fin n) :
    SignType.sign (biasMatrix (normalized r A) w i j) = SignType.sign (normalized r A i j) ∧
      SignType.sign (normalized r A i j) = -SignType.sign (A i j) := by
  have h1 : biasMatrix (normalized r A) w i j = normalized r A i j / w j := by
    simp only [biasMatrix, Matrix.of_apply]
  have h2 : normalized r A i j = -A i j / r i := by
    simp only [normalized, Matrix.of_apply]
  exact ⟨by rw [h1, sg_sign_div_pos (hw j)], by rw [h2, sg_sign_div_pos (hr i), sg_sign_neg]⟩

/-! ## Theorem 4.3 -/

lemma sum4_comm {ι κ : Type*} (F' : Finset ι) (s : ι → Finset κ)
    (g : ι → κ → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ S ∈ F', ∑ i ∈ s S, g S i a b = ∑ S ∈ F', ∑ i ∈ s S, ∑ a, ∑ b, g S i a b := by
  calc ∑ a, ∑ b, ∑ S ∈ F', ∑ i ∈ s S, g S i a b
      = ∑ a, ∑ S ∈ F', ∑ i ∈ s S, ∑ b, g S i a b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun S _ => Finset.sum_comm
    _ = ∑ S ∈ F', ∑ i ∈ s S, ∑ a, ∑ b, g S i a b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun S _ => Finset.sum_comm

lemma adj_term (S : Finset (Fin n)) (p : Fin n → ℝ) (l : ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) :
    ∑ a, ∑ b, l * ((if a = i then 1 else 0) - (if a ∈ S then (S.card : ℝ)⁻¹ else 0)) * p b *
      Δ a b = l * contrastEntry S p Δ i := by
  have h1 : ∀ a, ∑ b, l * ((if a = i then 1 else 0) - (if a ∈ S then (S.card : ℝ)⁻¹ else 0)) *
      p b * Δ a b =
      (if a = i then l * (Δ *ᵥ p) a else 0) -
        (if a ∈ S then l * (S.card : ℝ)⁻¹ * (Δ *ᵥ p) a else 0) := by
    intro a
    have e : ∑ b, l * ((if a = i then 1 else 0) - (if a ∈ S then (S.card : ℝ)⁻¹ else 0)) *
        p b * Δ a b =
        l * ((if a = i then 1 else 0) - (if a ∈ S then (S.card : ℝ)⁻¹ else 0)) * (Δ *ᵥ p) a := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ i), Finset.sum_ite_mem_eq, ← Finset.mul_sum]
  unfold contrastEntry
  ring

theorem contrastAdjoint_spec_proof (F : Finset (Finset (Fin n)))
    (p : Finset (Fin n) → Fin n → ℝ)
    (lam : Finset (Fin n) → Fin n → ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ) :
    ∑ a, ∑ b, contrastAdjoint F p lam a b * Δ a b =
      ∑ S ∈ F.filter (fun S => 2 ≤ S.card), ∑ i ∈ S, lam S i * contrastEntry S (p S) Δ i := by
  simp only [contrastAdjoint, Matrix.of_apply, Finset.sum_mul]
  refine (sum4_comm _ (fun S => S) _).trans ?_
  exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ =>
    adj_term S (p S) (lam S i) Δ i

lemma frob_gauge_perp (G Δ : Matrix (Fin n) (Fin n) ℝ) (hG : IsGauge G) (hΔ : InGaugePerp Δ) :
    ∑ a, ∑ b, G a b * Δ a b = 0 := by
  obtain ⟨c, hc⟩ := hG
  simp only [hc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Finset.mul_sum, hΔ b, mul_zero]

lemma frob_diag (ν : Fin n → ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ) :
    ∑ a, ∑ b, diagonal ν a b * Δ a b = ∑ i, ν i * Δ i i := by
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- Weak duality core: `𝟏ᵀ ν ≤ ⟨(ℒ)ᵀ λ, Δ⟩_F = ∑ λ_{S,i} (ℒ Δ)_{S,i}` on `𝒞_cmd`. -/
lemma weak_core (F : Finset (Finset (Fin n))) (p lam : Finset (Fin n) → Fin n → ℝ)
    (ν : Fin n → ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ) (hν : ∀ i, 0 ≤ ν i)
    (hG : IsGauge (contrastAdjoint F p lam - diagonal ν)) (hΔ : InGaugePerp Δ)
    (hdiag : ∀ i, 1 ≤ Δ i i) :
    ∑ i, ν i ≤
      ∑ S ∈ F.filter (fun S => 2 ≤ S.card), ∑ i ∈ S, lam S i * contrastEntry S (p S) Δ i := by
  rw [← contrastAdjoint_spec_proof]
  have h0 := frob_gauge_perp _ _ hG hΔ
  have hsplit : ∑ a, ∑ b, (contrastAdjoint F p lam - diagonal ν) a b * Δ a b =
      ∑ a, ∑ b, contrastAdjoint F p lam a b * Δ a b - ∑ a, ∑ b, diagonal ν a b * Δ a b := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [Matrix.sub_apply, sub_mul]
  rw [hsplit, frob_diag] at h0
  have h1 : ∑ i, ν i ≤ ∑ i, ν i * Δ i i :=
    Finset.sum_le_sum fun i _ => le_mul_of_one_le_right (hν i) (hdiag i)
  linarith

theorem thm_4_3_certificate_proof (F : Finset (Finset (Fin n)))
    (p σ : Finset (Fin n) → Fin n → ℝ)
    (lam : Finset (Fin n) → Fin n → ℝ) (ν : Fin n → ℝ) (hdual : DualFeasible F p σ lam ν)
    (Δ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (hprimal : PrimalFeasible F p σ Δ t) :
    ∑ i, ν i ≤ t := by
  obtain ⟨hν, hG, hσ⟩ := hdual
  obtain ⟨hΔ, hdiag, ht, hE⟩ := hprimal
  have h1 := weak_core F p lam ν Δ hν hG hΔ hdiag
  have h2 : ∑ S ∈ F.filter (fun S => 2 ≤ S.card), ∑ i ∈ S, lam S i * contrastEntry S (p S) Δ i ≤
      t * ∑ S ∈ F.filter (fun S => 2 ≤ S.card), ∑ i ∈ S, σ S i * |lam S i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hS' := Finset.mem_filter.1 hS
    have hb := hE S hS'.1 hS'.2 i hi
    calc lam S i * contrastEntry S (p S) Δ i ≤ |lam S i * contrastEntry S (p S) Δ i| :=
          le_abs_self _
      _ = |lam S i| * |contrastEntry S (p S) Δ i| := abs_mul _ _
      _ ≤ |lam S i| * (t * σ S i) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = t * (σ S i * |lam S i|) := by ring
  have h3 := mul_le_mul_of_nonneg_left hσ ht
  linarith

theorem thm_4_3_feasible_proof (hn : 2 ≤ n) :
    InGaugePerp (((n : ℝ) / (n - 1)) • (1 - (n : ℝ)⁻¹ • allOnes n)) ∧
      ∀ i, (((n : ℝ) / (n - 1)) • (1 - (n : ℝ)⁻¹ • allOnes n)) i i = 1 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hentry : ∀ i j : Fin n, (((n : ℝ) / (n - 1)) • (1 - (n : ℝ)⁻¹ • allOnes n)) i j =
      (n : ℝ) / (n - 1) * ((if i = j then 1 else 0) - (n : ℝ)⁻¹) := by
    intro i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, allOnes, Matrix.of_apply,
      smul_eq_mul, mul_one]
  refine ⟨fun j => ?_, fun i => ?_⟩
  · simp only [hentry]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn0,
      sub_self, mul_zero]
  · rw [hentry, ite_eq_left rfl]
    field_simp

theorem thm_4_3_holder_margin_proof (F : Finset (Finset (Fin n)))
    (p pt σ σQ : Finset (Fin n) → Fin n → ℝ)
    (hσQ : ∀ S i, σ S i ≤ σQ S i) (lam : Finset (Fin n) → Fin n → ℝ) (ν : Fin n → ℝ)
    (hdual : DualFeasible F pt σQ lam ν) (Mbox L : ℝ)
    (hL : ∀ Δ : Matrix (Fin n) (Fin n) ℝ, InGaugePerp Δ → (∀ a b, |Δ a b| ≤ Mbox) →
      ∀ S ∈ F, 2 ≤ S.card → ∀ i ∈ S,
        |contrastEntry S (p S) Δ i - contrastEntry S (pt S) Δ i| ≤ Mbox * L)
    (Δ : Matrix (Fin n) (Fin n) ℝ) (hbox : ∀ a b, |Δ a b| ≤ Mbox) (t : ℝ)
    (hprimal : PrimalFeasible F p σ Δ t) :
    ∑ i, ν i - Mbox * L * ∑ S ∈ F.filter (fun S => 2 ≤ S.card), ∑ i ∈ S, |lam S i| ≤ t := by
  obtain ⟨hν, hG, hσ⟩ := hdual
  obtain ⟨hΔ, hdiag, ht, hE⟩ := hprimal
  have h1 := weak_core F pt lam ν Δ hν hG hΔ hdiag
  have h2 : ∑ S ∈ F.filter (fun S => 2 ≤ S.card), ∑ i ∈ S,
        lam S i * contrastEntry S (pt S) Δ i ≤
      ∑ S ∈ F.filter (fun S => 2 ≤ S.card), ∑ i ∈ S,
        (t * (σQ S i * |lam S i|) + Mbox * L * |lam S i|) := by
    refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun i hi => ?_
    have hS' := Finset.mem_filter.1 hS
    have hb := abs_le.1 (hE S hS'.1 hS'.2 i hi)
    have hd := abs_le.1 (hL Δ hΔ hbox S hS'.1 hS'.2 i hi)
    have hσt : t * σ S i ≤ t * σQ S i := mul_le_mul_of_nonneg_left (hσQ S i) ht
    have habs : |contrastEntry S (pt S) Δ i| ≤ t * σQ S i + Mbox * L :=
      abs_le.2 ⟨by linarith, by linarith⟩
    calc lam S i * contrastEntry S (pt S) Δ i ≤ |lam S i * contrastEntry S (pt S) Δ i| :=
          le_abs_self _
      _ = |lam S i| * |contrastEntry S (pt S) Δ i| := abs_mul _ _
      _ ≤ |lam S i| * (t * σQ S i + Mbox * L) := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = t * (σQ S i * |lam S i|) + Mbox * L * |lam S i| := by ring
  have h2' : ∑ S ∈ F.filter (fun S => 2 ≤ S.card), ∑ i ∈ S,
        (t * (σQ S i * |lam S i|) + Mbox * L * |lam S i|) =
      t * ∑ S ∈ F.filter (fun S => 2 ≤ S.card), ∑ i ∈ S, σQ S i * |lam S i| +
        Mbox * L * ∑ S ∈ F.filter (fun S => 2 ≤ S.card), ∑ i ∈ S, |lam S i| := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have h3 := mul_le_mul_of_nonneg_left hσ ht
  linarith

theorem thm_4_3_cmd_independence_proof (B : Matrix (Fin n) (Fin n) ℝ) :
    ((∃ t : ℝ, 0 < t ∧ ∀ i, 1 ≤ (t • projPerp B) i i) ↔
        ∀ i, (n : ℝ)⁻¹ * ∑ k, B k i < B i i) ∧
      (∀ i, 0 < !![(1 : ℝ), 0; 5, 1] i i) ∧ projPerp !![(1 : ℝ), 0; 5, 1] 0 0 = -2 ∧
      projPerp !![(-1 : ℝ), 0; -3, 1] 0 0 = 1 ∧ !![(-1 : ℝ), 0; -3, 1] 0 0 = -1 := by
  have hP : ∀ i, projPerp B i i = B i i - (n : ℝ)⁻¹ * ∑ k, B k i := fun i => by
    simp only [projPerp, Matrix.of_apply]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, ht, h⟩ i
    have hi := h i
    rw [Matrix.smul_apply, smul_eq_mul, hP] at hi
    by_contra hcon
    push Not at hcon
    nlinarith
  · intro h
    have hpos : ∀ i, 0 < projPerp B i i := fun i => by rw [hP]; linarith [h i]
    have hsum : 0 ≤ ∑ i, (projPerp B i i)⁻¹ :=
      Finset.sum_nonneg fun i _ => (inv_pos.2 (hpos i)).le
    refine ⟨1 + ∑ i, (projPerp B i i)⁻¹, by linarith, fun i => ?_⟩
    rw [Matrix.smul_apply, smul_eq_mul]
    have hle : (projPerp B i i)⁻¹ ≤ 1 + ∑ j, (projPerp B j j)⁻¹ := by
      have := Finset.single_le_sum (f := fun j => (projPerp B j j)⁻¹)
        (fun j _ => (inv_pos.2 (hpos j)).le) (Finset.mem_univ i)
      linarith
    calc (1 : ℝ) = (projPerp B i i)⁻¹ * projPerp B i i := (inv_mul_cancel₀ (hpos i).ne').symm
      _ ≤ (1 + ∑ j, (projPerp B j j)⁻¹) * projPerp B i i :=
          mul_le_mul_of_nonneg_right hle (hpos i).le
  · intro i
    fin_cases i <;> simp
  · simp [projPerp, Fin.sum_univ_two]
    norm_num
  · simp [projPerp, Fin.sum_univ_two]
    norm_num
  · simp

end SimplexGauge
