-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Definitions for the projective gauge statements

Species are indexed by `Fin n`; vectors are `Fin n → ℝ` and matrices are
`Matrix (Fin n) (Fin n) ℝ`.

* `IsEquilibrium r A x`: `x ≥ 0` and `r i + (A x) i = 0` on the support of `x` (§1.3). The support of
  `x` is the subset `S`; the zero vector is the empty state of the `2^n`-state assembly graph.
* `growth r A x l = r l + (A x) l`: the invasion growth rate `g_l(S)`.
* `IsSaturated r A x`: an equilibrium with `g_l ≤ 0` for every absent `l` (the LCP solutions).
* `gaugeR`, `gaugeA`: the transformation `r̃ = S_r r`, `Ã = S_r (α A - r cᵀ)` of (2.1).
* `phi α c x = x / (α + cᵀ x)`: the map `Φ_{α,c}`; `domD`, `domDt`: its positive-denominator domains.
* `TwoSidedAdmissible`, `GaugeBijection`: two-sided admissibility and the exact bijection of
  equilibria and saturated equilibria of Theorem 2.1(2).
* `normalized r A = -A_ij / r_i` (the matrix `B`), `gaugeB α B c = α B + 𝟏 cᵀ`, the B-system
  `IsBEquilibrium B` (the gLV system with `r = 𝟏`, `A = -B`).
* `IsGauge`, `InGaugePerp`, `projPerp`: the gauge subspace `𝒢`, its complement `𝒢^⊥` and `Π_{𝒢^⊥}`.
* `VGStable B`: Volterra–Goh diagonal stability, `D B + Bᵀ D ≻ 0` for a positive diagonal `D`.
-/

@[expose] public section

namespace SimplexGauge

open Matrix

variable {n : ℕ}

/-- The all-ones vector `𝟏`. -/
def ones (n : ℕ) : Fin n → ℝ := fun _ => 1

/-- The indicator vector `𝟏_S` of a subset `S`. -/
def ind (S : Finset (Fin n)) : Fin n → ℝ := fun i => if i ∈ S then 1 else 0

/-- An equilibrium of the gLV system `ẋ_i = x_i (r_i + (A x)_i)` in the sense of §1.3: `x ≥ 0` and
`r_i + (A x)_i = 0` for every `i` in the support `S = {i | x_i ≠ 0}`. -/
def IsEquilibrium (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ i, x i ≠ 0 → r i + (A *ᵥ x) i = 0

/-- The invasion growth rate `g_l(S) = r_l + (A x(S))_l`. -/
def growth (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (l : Fin n) : ℝ :=
  r l + (A *ᵥ x) l

/-- A saturated (uninvadable) equilibrium: an equilibrium with `g_l(S) ≤ 0` for every absent `l`,
i.e. a solution of the linear complementarity problem of §1.3. -/
def IsSaturated (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  IsEquilibrium r A x ∧ ∀ l, x l = 0 → growth r A x l ≤ 0

/-- The relative abundance vector `p = x / N`, `N = ∑_j x_j`. -/
noncomputable def composition (x : Fin n → ℝ) : Fin n → ℝ := (∑ j, x j)⁻¹ • x

/-- The transformed growth vector `r̃ = S_r r` with `S_r = diag(s)`. -/
def gaugeR (s r : Fin n → ℝ) : Fin n → ℝ := fun i => s i * r i

/-- The transformed interaction matrix `Ã = S_r (α A - r cᵀ)` with `S_r = diag(s)` (2.1). -/
def gaugeA (α : ℝ) (s r c : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => s i * (α * A i j - r i * c j)

/-- The projective map `Φ_{α,c}(x) = x / (α + cᵀ x)`. -/
noncomputable def phi (α : ℝ) (c x : Fin n → ℝ) : Fin n → ℝ := (α + c ⬝ᵥ x)⁻¹ • x

/-- The printed inverse `Φ_{α,c}^{-1}(x̃) = α x̃ / (1 - cᵀ x̃)`. -/
noncomputable def phiInv (α : ℝ) (c y : Fin n → ℝ) : Fin n → ℝ := (α / (1 - c ⬝ᵥ y)) • y

/-- The domain `𝒟_{α,c} = {x ≥ 0 : α + cᵀ x > 0}`. -/
def domD (α : ℝ) (c : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ 0 < α + c ⬝ᵥ x}

/-- The domain `𝒟̃_c = {x̃ ≥ 0 : 1 - cᵀ x̃ > 0}`. -/
def domDt (c : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ 0 < 1 - c ⬝ᵥ y}

/-- Two-sided admissibility (Theorem 2.1(2)): every equilibrium of `(r, A)` lies in `𝒟_{α,c}` and
every equilibrium of `(r̃, Ã)` lies in `𝒟̃_c`. -/
def TwoSidedAdmissible (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (s c : Fin n → ℝ) :
    Prop :=
  (∀ x, IsEquilibrium r A x → 0 < α + c ⬝ᵥ x) ∧
    ∀ y, IsEquilibrium (gaugeR s r) (gaugeA α s r c A) y → 0 < 1 - c ⬝ᵥ y

/-- For every equilibrium `x` of `(r, A)`, `Φ_{α,c}(x)` has the same support, the same relative
abundances, and invasion rates of the same sign as `x`. -/
def PreservesData (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (s c : Fin n → ℝ) :
    Prop :=
  ∀ x, IsEquilibrium r A x →
    (∀ i, phi α c x i ≠ 0 ↔ x i ≠ 0) ∧ composition (phi α c x) = composition x ∧
      ∀ l, SignType.sign (growth (gaugeR s r) (gaugeA α s r c A) (phi α c x) l) =
        SignType.sign (growth r A x l)

/-- `Φ_{α,c}` induces an exact bijection between all equilibria, and between all saturated (LCP)
equilibria, of `(r, A)` and `(r̃, Ã)` over all supports, preserving supports, relative abundances
and invasion signs; the equilibria of `(r, A)` lie in the domain `𝒟_{α,c}` of `Φ_{α,c}`. -/
def GaugeBijection (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (s c : Fin n → ℝ) :
    Prop :=
  (∀ x, IsEquilibrium r A x → 0 < α + c ⬝ᵥ x) ∧ PreservesData r A α s c ∧
    Set.BijOn (phi α c) {x | IsEquilibrium r A x}
      {y | IsEquilibrium (gaugeR s r) (gaugeA α s r c A) y} ∧
    Set.BijOn (phi α c) {x | IsSaturated r A x}
      {y | IsSaturated (gaugeR s r) (gaugeA α s r c A) y}

/-- The normalized interaction matrix `B_ij = -A_ij / r_i` (§1.3). -/
noncomputable def normalized (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => -A i j / r i

/-- The gauge-shifted normalized matrix `α B + 𝟏 cᵀ`. -/
def gaugeB (α : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => α * B i j + c j

/-- An equilibrium of the normalized system `B`: `x ≥ 0` and `(B x)_i = 1` on the support of `x`
(equivalently, an equilibrium of the gLV system with `r = 𝟏` and `A = -B`). -/
def IsBEquilibrium (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  IsEquilibrium (ones n) (-B) x

/-- `S` is coexisting for `B`: `B_SS x = 𝟏_S` has a solution `x > 0` (extended by zero off `S`). -/
def Coexisting (B : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) : Prop :=
  ∃ x, IsBEquilibrium B x ∧ ∀ i, 0 < x i ↔ i ∈ S

/-- The principal block `B_SS`. -/
def block (B : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) : Matrix S S ℝ :=
  B.submatrix Subtype.val Subtype.val

/-- `M` lies in the rank-one gauge subspace `𝒢 = {𝟏 cᵀ}`: all rows of `M` are equal. -/
def IsGauge (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ c : Fin n → ℝ, ∀ i j, M i j = c j

/-- `Δ ∈ 𝒢^⊥ = {Δ : 𝟏ᵀ Δ = 0}`: every column of `Δ` sums to zero. -/
def InGaugePerp (Δ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ j, ∑ i, Δ i j = 0

/-- The projection `Π_{𝒢^⊥}(B) = (I - 𝟏𝟏ᵀ/n) B`. -/
noncomputable def projPerp (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => B i j - (n : ℝ)⁻¹ * ∑ k, B k j

/-- Volterra–Goh diagonal stability: `D B + Bᵀ D ≻ 0` for some positive diagonal `D`. -/
def VGStable (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧ (diagonal d * B + Bᵀ * diagonal d).PosDef

/-- The entry `(ℒ(Δ))_{(S,i)} = (Δ p)_i - |S|⁻¹ ∑_{k ∈ S} (Δ p)_k` of the compositional-contrast
operator (2.2) at a subset `S` with composition `p`. -/
noncomputable def contrastEntry (S : Finset (Fin n)) (p : Fin n → ℝ)
    (Δ : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  (Δ *ᵥ p) i - (S.card : ℝ)⁻¹ * ∑ k ∈ S, (Δ *ᵥ p) k

/-- `ℒ_ℱ(Δ) = 0`: every contrast entry vanishes on the subsets `S ∈ ℱ` with `|S| ≥ 2`. -/
def ContrastVanishes (F : Finset (Finset (Fin n))) (p : Finset (Fin n) → Fin n → ℝ)
    (Δ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ S ∈ F, 2 ≤ S.card → ∀ i ∈ S, contrastEntry S (p S) Δ i = 0

/-- `p(S)` (`S ∈ ℱ`) are relative abundance vectors supported exactly on `S`. -/
def IsCompositionFamily (F : Finset (Finset (Fin n))) (p : Finset (Fin n) → Fin n → ℝ) : Prop :=
  ∀ S ∈ F, (∀ i, 0 ≤ p S i) ∧ (∀ i, p S i ≠ 0 ↔ i ∈ S) ∧ ∑ i, p S i = 1

/-- `B` realizes the compositions `p(S)` (`S ∈ ℱ`) with biomasses `N(S) > 0`: the vector
`x(S) = N(S) p(S)` satisfies `B_SS x_S(S) = 𝟏_S`, i.e. `(B p(S))_i = 1 / N(S)` for `i ∈ S`. -/
def RealizesWith (B : Matrix (Fin n) (Fin n) ℝ) (F : Finset (Finset (Fin n)))
    (p : Finset (Fin n) → Fin n → ℝ) (N : Finset (Fin n) → ℝ) : Prop :=
  ∀ S ∈ F, 0 < N S ∧ ∀ i ∈ S, (B *ᵥ p S) i = (N S)⁻¹

/-- The monoculture-preserving ray `B̃(α) = α B + (1 - α) 𝟏 kᵀ`, `k_j = B_jj` (3.1). -/
def monoRay (B : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  gaugeB α B ((1 - α) • fun j => B j j)

/-- `I_adm(B)`: the parameters `α > 0` at which the ray (3.1) is two-sidedly admissible, i.e.
`α + (1-α) kᵀ x > 0` on every equilibrium `x` of `B` and `1 - (1-α) kᵀ x̃ > 0` on every
equilibrium `x̃` of `B̃(α)`. -/
def admSet (B : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
  {α | 0 < α ∧ TwoSidedAdmissible (ones n) (-B) α (ones n) ((1 - α) • fun j => B j j)}

/-- The bias-scaled matrix `B^{(w)} = B W⁻¹`, `W = diag(w)`. -/
noncomputable def biasMatrix (B : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => B i j / w j

/-- The observed total `N_obs = ∑_k w_k x_k`. -/
def obsBiomass (w x : Fin n → ℝ) : ℝ := ∑ k, w k * x k

/-- Observed relative abundances `p^obs_j = w_j x_j / N_obs`. -/
noncomputable def obsComposition (w x : Fin n → ℝ) : Fin n → ℝ :=
  composition fun j => w j * x j

/-- The augmented calibration design matrix `Q_ℳ = [P^obs_ℳ, δ̄_ℳ]` of Theorem 3.2, with rows
indexed by the calibration subsets `S_a` (`a < m`) with observed compositions `P a`, and columns
`Sum.inl j` (the column `p^obs_j`) and `Sum.inr ()` (the column `δ̄_a = |S_a|⁻¹ ∑_{i ∈ S_a} (Δ p_a)_i`). -/
noncomputable def designQ {m : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ) (S : Fin m → Finset (Fin n))
    (P : Fin m → Fin n → ℝ) : Matrix (Fin m) (Fin n ⊕ Unit) ℝ :=
  Matrix.of fun a col =>
    Sum.elim (fun j => P a j) (fun _ => ((S a).card : ℝ)⁻¹ * ∑ i ∈ S a, (Δ *ᵥ P a) i) col

/-- The observed-composition block `P^obs_ℳ` of `Q_ℳ`. -/
def designP {m : ℕ} (P : Fin m → Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun a j => P a j

/-- The parameter vector `θ = (c̃ᵀ, α̃)ᵀ`. -/
def theta (c : Fin n → ℝ) (α : ℝ) : Fin n ⊕ Unit → ℝ :=
  Sum.elim c fun _ => α

/-- The Euclidean norm `‖v‖₂ = √(vᵀ v)`. -/
noncomputable def l2norm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

/-- The smallest singular value `σ_min(Q) = inf_{v ≠ 0} ‖Q v‖₂ / ‖v‖₂`. -/
noncomputable def smin {ι κ : Type*} [Fintype ι] [Fintype κ] (Q : Matrix ι κ ℝ) : ℝ :=
  ⨅ v : {v : κ → ℝ // v ≠ 0}, l2norm (Q *ᵥ v.1) / l2norm v.1

/-- The smallest eigenvalue of a symmetric matrix by the Rayleigh–Ritz characterization,
`λ_min(K) = inf_{v ≠ 0} vᵀ K v / vᵀ v`. -/
noncomputable def lamMin {κ : Type*} [Fintype κ] (K : Matrix κ κ ℝ) : ℝ :=
  ⨅ v : {v : κ → ℝ // v ≠ 0}, (v.1 ⬝ᵥ (K *ᵥ v.1)) / (v.1 ⬝ᵥ v.1)

/-- The least-squares solution operator `Q⁺ = (Qᵀ Q)⁻¹ Qᵀ` of a full-column-rank design. -/
noncomputable def pinv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Q : Matrix ι κ ℝ) : Matrix κ ι ℝ :=
  (Qᵀ * Q)⁻¹ * Qᵀ

/-- The all-ones matrix `𝟏𝟏ᵀ`. -/
def allOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1

/-- The diagonally stable gauge slice `{(α, c) : α > 0, D(αB + 𝟏cᵀ) + (αB + 𝟏cᵀ)ᵀ D ≻ 0}` for
`D = diag(d)` (Theorem 2.2(3)). -/
def lmiSlice (B : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  {pc | 0 < pc.1 ∧
    (diagonal d * gaugeB pc.1 B pc.2 + (gaugeB pc.1 B pc.2)ᵀ * diagonal d).PosDef}

/-- `dim ker ℒ_ℱ = 1`: the kernel of the contrast operator on `𝒢^⊥` is a line `ℝ Δ₀`, `Δ₀ ≠ 0`. -/
def KernelIsLine (F : Finset (Finset (Fin n))) (p : Finset (Fin n) → Fin n → ℝ) : Prop :=
  ∃ Δ₀ : Matrix (Fin n) (Fin n) ℝ, Δ₀ ≠ 0 ∧
    ∀ Δ, (InGaugePerp Δ ∧ ContrastVanishes F p Δ) ↔ ∃ t : ℝ, Δ = t • Δ₀

/-- The admissible calibration fiber `{θ : Q_ℳ θ = y_ℳ, α̃ > 0, R θ > 0}` of Theorem 3.2(2). With
`R = Q_ℱ` (one row per observed subset `S ∈ ℱ`), `(R θ)_S = 1/Ñ(S)`, so `R θ > 0` says `Ñ(S) > 0`. -/
def calibFiber {m k : ℕ} (Q : Matrix (Fin m) (Fin n ⊕ Unit) ℝ) (y : Fin m → ℝ)
    (R : Matrix (Fin k) (Fin n ⊕ Unit) ℝ) : Set (Fin n ⊕ Unit → ℝ) :=
  {θ | Q *ᵥ θ = y ∧ 0 < θ (Sum.inr ()) ∧ ∀ s, 0 < (R *ᵥ θ) s}

/-- The entry `B̃_ij(θ) = α̃ Δ_ij + c̃_j` of `B̃ = α̃ Δ + 𝟏 c̃ᵀ` as a function of `θ = (c̃, α̃)`. -/
def fiberEntry (Δ : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (θ : Fin n ⊕ Unit → ℝ) : ℝ :=
  θ (Sum.inr ()) * Δ i j + θ (Sum.inl j)

/-- The naive `OD₆₀₀ × 16S` abundances `x̂^naive_j = OD · p^obs_j`, `OD = ∑_k β_k x_k` (Theorem 4.1). -/
noncomputable def naiveAbundance (w β x : Fin n → ℝ) : Fin n → ℝ :=
  (∑ k, β k * x k) • obsComposition w x

/-- The solution of `B_SS x_S = 𝟏_S` extended by zero off `S`. -/
noncomputable def blockSolution (B : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    Fin n → ℝ :=
  fun i => if h : i ∈ S then ((block B S)⁻¹ *ᵥ fun _ => (1 : ℝ)) ⟨i, h⟩ else 0

/-- The matrix of `(ℒ_ℱ)ᵀ λ`: the adjoint of the contrast operator applied to multipliers
`λ_{S,i}` (`S ∈ ℱ`, `|S| ≥ 2`, `i ∈ S`), so that `⟨(ℒ_ℱ)ᵀ λ, Δ⟩_F = ∑ λ_{S,i} (ℒ_ℱ Δ)_{S,i}`. -/
noncomputable def contrastAdjoint (F : Finset (Finset (Fin n))) (p : Finset (Fin n) → Fin n → ℝ)
    (lam : Finset (Fin n) → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => ∑ S ∈ F.filter (fun S => 2 ≤ S.card), ∑ i ∈ S,
    lam S i * ((if a = i then 1 else 0) - (if a ∈ S then (S.card : ℝ)⁻¹ else 0)) * p S b

/-- Primal feasibility for the LP (4.1): `Δ ∈ 𝒞_cmd` (`Δ ∈ 𝒢^⊥`, `Δ_ii ≥ 1`), `t ≥ 0`, and
`|(ℒ_ℱ Δ)_{S,i}| ≤ t σ_{S,i}`. -/
def PrimalFeasible (F : Finset (Finset (Fin n))) (p σ : Finset (Fin n) → Fin n → ℝ)
    (Δ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Prop :=
  InGaugePerp Δ ∧ (∀ i, 1 ≤ Δ i i) ∧ 0 ≤ t ∧
    ∀ S ∈ F, 2 ≤ S.card → ∀ i ∈ S, |contrastEntry S (p S) Δ i| ≤ t * σ S i

/-- Dual feasibility for (4.2): `ν ≥ 0`, `(ℒ_ℱ)ᵀ λ - diag(ν) ∈ 𝒢`, `∑ σ_{S,i} |λ_{S,i}| ≤ 1`. -/
def DualFeasible (F : Finset (Finset (Fin n))) (p σ : Finset (Fin n) → Fin n → ℝ)
    (lam : Finset (Fin n) → Fin n → ℝ) (ν : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ ν i) ∧ IsGauge (contrastAdjoint F p lam - diagonal ν) ∧
    ∑ S ∈ F.filter (fun S => 2 ≤ S.card), ∑ i ∈ S, σ S i * |lam S i| ≤ 1

/-- The cross-replicate Gram matrix `G_cross = ½ ∑_a (u_a⁽¹⁾ u_a⁽²⁾ᵀ + u_a⁽²⁾ u_a⁽¹⁾ᵀ)` (4.3). -/
noncomputable def gramCross {m q : ℕ} (u1 u2 : Fin m → Fin q → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j => (1 / 2) * ∑ a, (u1 a i * u2 a j + u2 a i * u1 a j)

/-- The replicate-noise Gram matrix `D_rep = ½ ∑_a (u_a⁽¹⁾ - u_a⁽²⁾)(u_a⁽¹⁾ - u_a⁽²⁾)ᵀ` (4.3). -/
noncomputable def gramRep {m q : ℕ} (u1 u2 : Fin m → Fin q → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j => (1 / 2) * ∑ a, (u1 a i - u2 a i) * (u1 a j - u2 a j)

/-- The mean `ū = (2m)⁻¹ ∑_a (u_a⁽¹⁾ + u_a⁽²⁾)`, so that `G_cross 𝟏 = m ū` for simplex data. -/
noncomputable def meanU {m q : ℕ} (u1 u2 : Fin m → Fin q → ℝ) : Fin q → ℝ :=
  fun i => (2 * (m : ℝ))⁻¹ * ∑ a, (u1 a i + u2 a i)

/-- The Schur complement `G̃_cross = G_cross - m ū ūᵀ` eliminating `span{𝟏}`. -/
noncomputable def schurCross {m q : ℕ} (u1 u2 : Fin m → Fin q → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  gramCross u1 u2 - (m : ℝ) • vecMulVec (meanU u1 u2) (meanU u1 u2)

end SimplexGauge
