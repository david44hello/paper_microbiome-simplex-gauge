-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Standalone challenge definitions and paper statements

Self-contained statement file for `lake comparator` covering all 53 compared declarations of
"Relative Abundances and Monocultures Cannot Distinguish Globally Stable Competition from
Mutualism" (version 3 numbering). Imports only Mathlib.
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

open MeasureTheory

/-! ## §1.3 Notation and steady-state setup -/

/-- §1.3: for nonzero growth rates (in particular `r > 0`; Remark 3.3 uses
`r_i ≠ 0`), the equilibria of `(r, A)` are exactly the equilibria of the normalized matrix
`B_ij = -A_ij / r_i` (`B_SS x_S(S) = 𝟏_S`), and the normalized invasion rates satisfy
`g_l(S) / r_l = 1 - (B x(S))_l`. -/
theorem setup_normalized (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hr : ∀ i, r i ≠ 0)
    (x : Fin n → ℝ) :
    (IsEquilibrium r A x ↔ IsBEquilibrium (normalized r A) x) ∧
      ∀ l, growth r A x l / r l = 1 - (normalized r A *ᵥ x) l := by
  sorry

/-- §1.3: `Π_{𝒢^⊥}(B) = (I - 𝟏𝟏ᵀ/n) B` is the Frobenius-orthogonal projection onto
`𝒢^⊥`: it lies in `𝒢^⊥`, `B - Π_{𝒢^⊥}(B)` lies in `𝒢`, and `𝒢^⊥` is exactly the set of matrices
Frobenius-orthogonal to `𝒢`. -/
theorem setup_projection (B : Matrix (Fin n) (Fin n) ℝ) :
    InGaugePerp (projPerp B) ∧ IsGauge (B - projPerp B) ∧
      ∀ Δ : Matrix (Fin n) (Fin n) ℝ,
        InGaugePerp Δ ↔ ∀ M : Matrix (Fin n) (Fin n) ℝ, IsGauge M → ∑ i, ∑ j, M i j * Δ i j = 0 := by
  sorry

/-! ## §2 Projective rank-one gauge group and globally stable twins -/

/-- Theorem 2.1: for `α > 0`, `Φ_{α,c}(x) = x / (α + cᵀ x)` is a bijection
`𝒟_{α,c} → 𝒟̃_c` with inverse `x̃ ↦ α x̃ / (1 - cᵀ x̃)`. -/
theorem thm_2_1_phi_bijective (α : ℝ) (hα : 0 < α) (c : Fin n → ℝ) :
    Set.BijOn (phi α c) (domD α c) (domDt c) ∧
      Set.InvOn (phiInv α c) (phi α c) (domD α c) (domDt c) := by
  sorry

/-- Theorem 2.1(1): for every `x ∈ 𝒟_{α,c}`,
`r̃ + Ã Φ_{α,c}(x) = α / (α + cᵀ x) · S_r (r + A x)`, for arbitrary `r ∈ ℝⁿ`. -/
theorem thm_2_1_identity (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (hα : 0 < α)
    (s c : Fin n → ℝ) (hs : ∀ i, 0 < s i) (x : Fin n → ℝ) (hx : x ∈ domD α c) :
    gaugeR s r + gaugeA α s r c A *ᵥ phi α c x =
      (α / (α + c ⬝ᵥ x)) • gaugeR s (r + A *ᵥ x) := by
  sorry

/-- Theorem 2.1: when `r_i > 0` for all `i`, the normalized matrix transforms as
`B̃ = α B + 𝟏 cᵀ`, independently of `S_r`. -/
theorem thm_2_1_normalized (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (s c : Fin n → ℝ) (hs : ∀ i, 0 < s i) :
    normalized (gaugeR s r) (gaugeA α s r c A) = gaugeB α (normalized r A) c := by
  sorry

/-- Theorem 2.1(2), first part: an equilibrium `x(S) ∈ 𝒟_{α,c}` of `(r, A)` maps to an
equilibrium `x̃(S) = Φ_{α,c}(x(S)) ∈ 𝒟̃_c` of `(r̃, Ã)` with the same support and relative abundances;
the invasion rates are rescaled, `g̃_l(S) = α s_l / (α + cᵀ x(S)) · g_l(S)`, so their signs agree;
and saturation is preserved. -/
theorem thm_2_1_equilibrium_map (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (hα : 0 < α) (s c : Fin n → ℝ) (hs : ∀ i, 0 < s i) (x : Fin n → ℝ)
    (hx : IsEquilibrium r A x) (hD : 0 < α + c ⬝ᵥ x) :
    IsEquilibrium (gaugeR s r) (gaugeA α s r c A) (phi α c x) ∧ phi α c x ∈ domDt c ∧
      (∀ i, phi α c x i ≠ 0 ↔ x i ≠ 0) ∧ composition (phi α c x) = composition x ∧
      (∀ l, growth (gaugeR s r) (gaugeA α s r c A) (phi α c x) l =
        α * s l / (α + c ⬝ᵥ x) * growth r A x l) ∧
      (∀ l, SignType.sign (growth (gaugeR s r) (gaugeA α s r c A) (phi α c x) l) =
        SignType.sign (growth r A x l)) ∧
      (IsSaturated r A x ↔ IsSaturated (gaugeR s r) (gaugeA α s r c A) (phi α c x)) := by
  sorry

/-- Theorem 2.1(2), second part: `Φ_{α,c}` induces an exact bijection between all
equilibria and all saturated LCP equilibria of `(r, A)` and `(r̃, Ã)`, over all supports, if and only
if two-sided admissibility holds. -/
theorem thm_2_1_bijection_iff (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (hα : 0 < α)
    (s c : Fin n → ℝ) (hs : ∀ i, 0 < s i) :
    GaugeBijection r A α s c ↔ TwoSidedAdmissible r A α s c := by
  sorry

/-- Theorem 2.2(1), first claim: if `B̃ = α B + 𝟏 cᵀ` is Volterra–Goh
diagonally stable, then `α + cᵀ x(S) > 0` for every positive equilibrium `x(S)` of `B` on a
nonempty subset `S`. (The printed `α ≠ 0` is not needed.) -/
theorem thm_2_2_1_positive (B : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (c : Fin n → ℝ)
    (hst : VGStable (gaugeB α B c)) (x : Fin n → ℝ) (hx : IsBEquilibrium B x) (hne : x ≠ 0) :
    0 < α + c ⬝ᵥ x := by
  sorry

/-- Theorem 2.2(1), second claim: for `r > 0`, if both `B` and
`B̃ = α B + 𝟏 cᵀ` are Volterra–Goh diagonally stable (possibly with different `D`) and `α > 0`, then
two-sided admissibility holds automatically and `Φ_{α,c}` is an exact bijection of the saturated
LCP assembly graph. (The global asymptotic stability clause is `thm_2_2_1_global_stability`.) -/
theorem thm_2_2_1_admissible (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (hα : 0 < α) (s c : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hB : VGStable (normalized r A)) (hBt : VGStable (gaugeB α (normalized r A) c)) :
    TwoSidedAdmissible r A α s c ∧ GaugeBijection r A α s c := by
  sorry

/-- Theorem 2.2(1), last clause (Goh's Lyapunov function): if `B` is Volterra–Goh diagonally stable,
`r > 0`, and `x` is a positive equilibrium of `B` on its support `S`, then `x` is globally
asymptotically stable on the open face `ℝ_{>0}^S` for the flow `ẏ_i = r_i y_i (1 - (B y)_i)`: every
solution that stays in the face for `t ≥ 0` converges to `x`, and solutions that start close to `x`
stay close for all `t ≥ 0`. (Applied to `B̃`, this is the printed clause for every `x̃(S)`.) -/
theorem thm_2_2_1_global_stability (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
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
  sorry

/-- Theorem 2.2(2): for `n ≥ 2`, `γ > 0`, `0 < μ < 1/n`, `r = 𝟏` and
`c = -(γ + μ) 𝟏`: `B_comp = I + γ 𝟏𝟏ᵀ` (`A_ij = -γ`, `i ≠ j`) shifts to the mutualistic
`B̃_mut = B_comp + 𝟏 cᵀ = I - μ 𝟏𝟏ᵀ` (`Ã_ij = μ`); both are strictly Volterra–Goh stable with
`D = I`, with eigenvalues `{1, 1 + nγ}` and `{1, 1 - nμ}`; every nonempty subset coexists in both
with composition `p(S) = |S|⁻¹ 𝟏_S`; and the two systems share all equilibria, compositions,
invasion signs and saturated LCP graphs through `Φ_{1,c}`. -/
theorem thm_2_2_2_twins (hn : 2 ≤ n) (γ μ : ℝ) (hγ : 0 < γ) (hμ : 0 < μ) (hμn : μ < 1 / n) :
    gaugeB 1 (1 + γ • allOnes n) (-(γ + μ) • ones n) = 1 - μ • allOnes n ∧
      (∀ i j : Fin n, i ≠ j → (-(1 + γ • allOnes n)) i j = -γ ∧ (-(1 - μ • allOnes n)) i j = μ) ∧
      ((1 + γ • allOnes n) + (1 + γ • allOnes n)ᵀ).PosDef ∧
      ((1 - μ • allOnes n) + (1 - μ • allOnes n)ᵀ).PosDef ∧
      (1 + γ • allOnes n) *ᵥ ones n = (1 + n * γ) • ones n ∧
      (1 - μ • allOnes n) *ᵥ ones n = (1 - n * μ) • ones n ∧
      (∀ v : Fin n → ℝ, ∑ i, v i = 0 →
        (1 + γ • allOnes n) *ᵥ v = v ∧ (1 - μ • allOnes n) *ᵥ v = v) ∧
      (∀ S : Finset (Fin n), S.Nonempty →
        Coexisting (1 + γ • allOnes n) S ∧ Coexisting (1 - μ • allOnes n) S) ∧
      (∀ x, IsBEquilibrium (1 + γ • allOnes n) x → x ≠ 0 →
        composition x = ((Finset.univ.filter (fun i => x i ≠ 0)).card : ℝ)⁻¹ •
          ind (Finset.univ.filter (fun i => x i ≠ 0))) ∧
      (∀ x, IsBEquilibrium (1 - μ • allOnes n) x → x ≠ 0 →
        composition x = ((Finset.univ.filter (fun i => x i ≠ 0)).card : ℝ)⁻¹ •
          ind (Finset.univ.filter (fun i => x i ≠ 0))) ∧
      GaugeBijection (ones n) (-(1 + γ • allOnes n)) 1 (ones n) (-(γ + μ) • ones n) := by
  sorry

/-- Theorem 2.2(3): for any fixed `D = diag(d) ≻ 0`, the diagonally stable gauge
slice `{(α, c) : α > 0, D(αB + 𝟏cᵀ) + (αB + 𝟏cᵀ)ᵀ D ≻ 0}` is an open convex cone. -/
theorem thm_2_2_3_lmi_cone (B : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    IsOpen (lmiSlice B d) ∧ Convex ℝ (lmiSlice B d) ∧
      ∀ t : ℝ, 0 < t → ∀ pc ∈ lmiSlice B d, t • pc ∈ lmiSlice B d := by
  sorry

/-- Theorem 2.3(1): let `B ∉ 𝒢` realize the compositions `p(S)`, `S ∈ ℱ`,
with biomasses `N(S) > 0`, and let `dim ker ℒ_ℱ = 1`. A matrix `B̃ ∉ 𝒢` realizes the same
compositions with positive biomasses if and only if `B̃ = α B + 𝟏 cᵀ` with `α ≠ 0` and
`α / N(S) + cᵀ p(S) > 0` for all `S ∈ ℱ`. -/
theorem thm_2_3_1_converse (B : Matrix (Fin n) (Fin n) ℝ) (hB : ¬ IsGauge B)
    (F : Finset (Finset (Fin n))) (p : Finset (Fin n) → Fin n → ℝ) (hp : IsCompositionFamily F p)
    (N : Finset (Fin n) → ℝ) (hN : RealizesWith B F p N) (hker : KernelIsLine F p)
    (Bt : Matrix (Fin n) (Fin n) ℝ) (hBt : ¬ IsGauge Bt) :
    (∃ Nt, RealizesWith Bt F p Nt) ↔
      ∃ α : ℝ, ∃ c : Fin n → ℝ, α ≠ 0 ∧ Bt = gaugeB α B c ∧ ∀ S ∈ F, 0 < α / N S + c ⬝ᵥ p S := by
  sorry

/-- Theorem 2.3 ("uniquely"): for `B ∉ 𝒢` the representation `B̃ = α B + 𝟏 cᵀ` is unique. -/
theorem thm_2_3_unique (B : Matrix (Fin n) (Fin n) ℝ) (hB : ¬ IsGauge B) (α α' : ℝ)
    (c c' : Fin n → ℝ) (h : gaugeB α B c = gaugeB α' B c') : α = α' ∧ c = c' := by
  sorry

/-- Theorem 2.3(2a): if `B̃ = α B + 𝟏 cᵀ` realizes the compositions with
biomasses `Ñ(S) > 0` and matches one nonzero normalized invasion sign
`sgn(g̃_l(S)/r̃_l) = sgn(g_l(S)/r_l) ≠ 0` (`g_l(S)/r_l = 1 - N(S)(B p(S))_l`), then `α > 0`. -/
theorem thm_2_3_2a_sign (B : Matrix (Fin n) (Fin n) ℝ) (F : Finset (Finset (Fin n)))
    (p : Finset (Fin n) → Fin n → ℝ) (hp : IsCompositionFamily F p) (N : Finset (Fin n) → ℝ)
    (hN : RealizesWith B F p N) (α : ℝ) (c : Fin n → ℝ) (Nt : Finset (Fin n) → ℝ)
    (hNt : RealizesWith (gaugeB α B c) F p Nt) (S : Finset (Fin n)) (hS : S ∈ F) (l : Fin n)
    (hsign : SignType.sign (1 - Nt S * (gaugeB α B c *ᵥ p S) l) =
      SignType.sign (1 - N S * (B *ᵥ p S) l))
    (hne : SignType.sign (1 - N S * (B *ᵥ p S) l) ≠ 0) : 0 < α := by
  sorry

/-- Theorem 2.3(2b): if `B` and `B̃ = α B + 𝟏 cᵀ` are both Volterra–Goh
diagonally stable and some even-cardinality `S ∈ ℱ` carries the positive equilibrium
`x(S) = N(S) p(S)` of `B`, then `α > 0`. -/
theorem thm_2_3_2b_even (B : Matrix (Fin n) (Fin n) ℝ) (F : Finset (Finset (Fin n)))
    (p : Finset (Fin n) → Fin n → ℝ) (hp : IsCompositionFamily F p) (N : Finset (Fin n) → ℝ)
    (hN : RealizesWith B F p N) (α : ℝ) (c : Fin n → ℝ) (hstB : VGStable B)
    (hstBt : VGStable (gaugeB α B c)) (S : Finset (Fin n)) (hS : S ∈ F) (heven : Even S.card) :
    0 < α := by
  sorry

/-- Remark 2.4, first example: for `n = 2`, `B = 𝟏𝟏ᵀ ∈ 𝒢` realizes
`p({1,2}) = (1/2, 1/2)` with `dim ker ℒ_ℱ = 1` and `Π_{𝒢^⊥}(B) = 0`, while `B̃ = I₂ ∉ 𝒢` reproduces the
same composition outside `α B + 𝒢`. -/
theorem rem_2_4_rank_one :
    IsGauge (allOnes 2) ∧ projPerp (allOnes 2) = 0 ∧
      IsCompositionFamily {Finset.univ} (fun _ => ![1 / 2, 1 / 2]) ∧
      RealizesWith (allOnes 2) {Finset.univ} (fun _ => ![1 / 2, 1 / 2]) (fun _ => 1) ∧
      KernelIsLine {Finset.univ} (fun _ => ![(1 : ℝ) / 2, 1 / 2]) ∧
      ¬ IsGauge (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      RealizesWith 1 {Finset.univ} (fun _ => ![1 / 2, 1 / 2]) (fun _ => 2) ∧
      ∀ (α : ℝ) (c : Fin 2 → ℝ), (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ gaugeB α (allOnes 2) c := by
  sorry

/-- Remark 2.4, second example: for `n = 2`, `B = [[1,2],[0,1]]` (`D₁ = diag(1,5)`) and
`B̃ = -B + 𝟏 (3, 5/2) = [[2,1/2],[3,3/2]]` (`α = -1`, `D₂ = diag(3,1)`) are both strictly
diagonally stable, and neither has a coexisting pair. -/
theorem rem_2_4_odd_example :
    gaugeB (-1) !![1, 2; 0, 1] ![3, 5 / 2] = !![2, 1 / 2; 3, 3 / 2] ∧
      (diagonal ![1, 5] * !![(1 : ℝ), 2; 0, 1] + (!![(1 : ℝ), 2; 0, 1])ᵀ * diagonal ![1, 5]).PosDef ∧
      (diagonal ![3, 1] * !![(2 : ℝ), 1 / 2; 3, 3 / 2] +
        (!![(2 : ℝ), 1 / 2; 3, 3 / 2])ᵀ * diagonal ![3, 1]).PosDef ∧
      ¬ Coexisting !![(1 : ℝ), 2; 0, 1] Finset.univ ∧
      ¬ Coexisting !![(2 : ℝ), 1 / 2; 3, 3 / 2] Finset.univ := by
  sorry

/-- §2.1 exact rational check, the `n = 6` instance of Theorem 3.1(2): at `γ = 1/4` and
`α = 7/5`, the ray joins `A_ij = -1/4` to `Ã_ij = 3/20`, both matrices are strictly diagonally stable
with smallest eigenvalues `1` and `1/2`, all six carrying capacities are `K_i = 4/5`, `α` is
two-sidedly admissible, and all `63` compositions and `186` invasion signs (pairs `(S, l)`,
`l ∉ S`) are shared. -/
theorem sec2_rational_check_n6 :
    (∀ i j : Fin 6, i ≠ j → (-(1 + (1 / 4 : ℝ) • allOnes 6)) i j = -1 / 4 ∧
      (-monoRay (1 + (1 / 4 : ℝ) • allOnes 6) (7 / 5)) i j = 3 / 20) ∧
      (1 + (1 / 4 : ℝ) • allOnes 6) *ᵥ ones 6 = (5 / 2 : ℝ) • ones 6 ∧
      monoRay (1 + (1 / 4 : ℝ) • allOnes 6) (7 / 5) *ᵥ ones 6 = (1 / 2 : ℝ) • ones 6 ∧
      (∀ v : Fin 6 → ℝ, ∑ i, v i = 0 → (1 + (1 / 4 : ℝ) • allOnes 6) *ᵥ v = v ∧
        monoRay (1 + (1 / 4 : ℝ) • allOnes 6) (7 / 5) *ᵥ v = (7 / 5 : ℝ) • v) ∧
      (∀ i, (monoRay (1 + (1 / 4 : ℝ) • allOnes 6) (7 / 5) i i)⁻¹ = 4 / 5) ∧
      (7 / 5 : ℝ) ∈ admSet (1 + (1 / 4 : ℝ) • allOnes 6) ∧
      (Finset.univ.filter (fun S : Finset (Fin 6) => S.Nonempty)).card = 63 ∧
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 6) => S.Nonempty),
        (Finset.univ \ S).card) = 186 := by
  sorry

/-! ## §3 Monoculture blindness and sharp internal spike-in thresholds -/

/-- Theorem 3.1, main statement: for `B ∉ 𝒢` with `K_i = 1/B_ii > 0`, the ray
`B̃(α) = α B + (1-α) 𝟏 kᵀ` keeps every monoculture carrying capacity (`B̃(α)_ii = B_ii`), is the
gauge transform with `c = (1-α) k` (`Ã = -B̃(α)` at `r = 𝟏`, `S_r = I`), is nonconstant
(injective in `α`), and every `α ∈ I_adm(B)` preserves all coexisting compositions, invasion signs
and the saturated LCP assembly graph. -/
theorem thm_3_1_ray (B : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ i, 0 < B i i) (hB : ¬ IsGauge B) :
    (∀ α i, monoRay B α i i = B i i) ∧
      (∀ α, gaugeA α (ones n) (ones n) ((1 - α) • fun j => B j j) (-B) = -monoRay B α) ∧
      (∀ α β, monoRay B α = monoRay B β → α = β) ∧
      ∀ α ∈ admSet B, GaugeBijection (ones n) (-B) α (ones n) ((1 - α) • fun j => B j j) := by
  sorry

/-- Theorem 3.1(1), first claim: if `B_SS` is nonsingular on every coexisting
subset, then `I_adm(B)` contains an interval `[1, 1 + ε)`. -/
theorem thm_3_1_1_right (B : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ i, 0 < B i i)
    (hB : ¬ IsGauge B) (hnonsing : ∀ S, Coexisting B S → IsUnit (block B S).det) :
    ∃ ε > 0, Set.Ico 1 (1 + ε) ⊆ admSet B := by
  sorry

/-- Theorem 3.1(1), second claim: if every nonempty principal block `B_SS` is
nonsingular with `(B_SS⁻¹ 𝟏_S)_i ≠ 0` for all `i ∈ S`, then `I_adm(B)` contains an open interval
`(1 - ε, 1 + ε)`. -/
theorem thm_3_1_1_two_sided (B : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ i, 0 < B i i)
    (hB : ¬ IsGauge B)
    (hnondeg : ∀ S : Finset (Fin n), S.Nonempty →
      IsUnit (block B S).det ∧ ∀ i, ((block B S)⁻¹ *ᵥ fun _ => (1 : ℝ)) i ≠ 0) :
    ∃ ε > 0, Set.Ioo (1 - ε) (1 + ε) ⊆ admSet B := by
  sorry

/-- Theorem 3.1, proof of (1): for `B = [[1,-1],[-1,1]]` (`B ∉ 𝒢`, `K_i = 1`), the shifted
matrix has the spurious positive equilibrium `(1,1)/(2-2α)` for `0 < α < 1`, and
`I_adm(B) = [1, ∞)`. -/
theorem thm_3_1_singular_example :
    ¬ IsGauge !![(1 : ℝ), -1; -1, 1] ∧
      (∀ α : ℝ, 0 < α → α < 1 →
        IsBEquilibrium (monoRay !![(1 : ℝ), -1; -1, 1] α) ((2 - 2 * α)⁻¹ • ones 2) ∧
          0 < (2 - 2 * α)⁻¹) ∧
      admSet !![(1 : ℝ), -1; -1, 1] = Set.Ici 1 := by
  sorry

/-- Theorem 3.1(2), with unit growth rates `r = 𝟏` (so `A = -B`): for `n ≥ 2`,
`γ > 0` and `1 + γ < α < n(1+γ)/(n-1)`, `α ∈ I_adm(B_comp)` for `B_comp = I + γ 𝟏𝟏ᵀ`; the ray flips
every off-diagonal interaction from `A_ij = -γ` to `Ã_ij = α - 1 - γ > 0`; `B̃(α)` is strictly
Volterra–Goh stable with `D = I` (eigenvalues `α` on `𝟏^⊥` and `n(1+γ) - (n-1)α` on `𝟏`); all
compositions, invasion signs and the saturated LCP graph are preserved; and every carrying capacity
stays `K_i = (1+γ)⁻¹`. (Global asymptotic stability: `thm_2_2_1_global_stability` applied to `B̃(α)`.) -/
theorem thm_3_1_2_competitive (hn : 2 ≤ n) (γ : ℝ) (hγ : 0 < γ) (α : ℝ) (hα1 : 1 + γ < α)
    (hα2 : α < n * (1 + γ) / (n - 1)) :
    α ∈ admSet (1 + γ • allOnes n) ∧
      GaugeBijection (ones n) (-(1 + γ • allOnes n)) α (ones n)
        ((1 - α) • fun j => (1 + γ • allOnes n) j j) ∧
      (∀ i j : Fin n, i ≠ j → (-(1 + γ • allOnes n)) i j = -γ ∧
        (-monoRay (1 + γ • allOnes n) α) i j = α - 1 - γ ∧ 0 < α - 1 - γ) ∧
      (monoRay (1 + γ • allOnes n) α + (monoRay (1 + γ • allOnes n) α)ᵀ).PosDef ∧
      monoRay (1 + γ • allOnes n) α *ᵥ ones n = (n * (1 + γ) - (n - 1) * α) • ones n ∧
      (∀ v : Fin n → ℝ, ∑ i, v i = 0 → monoRay (1 + γ • allOnes n) α *ᵥ v = α • v) ∧
      ∀ i, (monoRay (1 + γ • allOnes n) α i i)⁻¹ = (1 + γ)⁻¹ := by
  sorry

/-- Theorem 3.1, proof of (2): for `B = [[1,2],[2,1]]` the off-diagonal entries of the
ray stay `1 + α > 0` for every `α > 0`. -/
theorem thm_3_1_noflip_example (α : ℝ) (hα : 0 < α) :
    monoRay !![(1 : ℝ), 2; 2, 1] α 0 1 = 1 + α ∧ monoRay !![(1 : ℝ), 2; 2, 1] α 1 0 = 1 + α ∧
      0 < 1 + α := by
  sorry

/-- Theorem 3.1, singleton admissible set: for `B` with rows `(1, -3, 2)`, `(-1, 1, 0)`,
`(0, -1, 1)`, `B` has positive diagonal, `B ∉ 𝒢`, and `I_adm(B) = {1}`. -/
theorem thm_3_1_singleton_example :
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![1, -3, 2; -1, 1, 0; 0, -1, 1]
    (∀ i, 0 < B i i) ∧ ¬ IsGauge B ∧ admSet B = {1} := by
  sorry

/-- Theorem 3.2, spike-in measurement (3.2): with read counts proportional to
`w_j x_j` and `w_sp x_sp` (common positive factor `κ`), `N̂_sp(S) = x_sp ∑_{j ∈ S} R_j / R_sp`
equals `N_obs(S) / w_sp`. -/
theorem thm_3_2_spikein_measurement (S : Finset (Fin n)) (w x : Fin n → ℝ)
    (hsupp : ∀ j, x j ≠ 0 → j ∈ S) (wsp xsp κ : ℝ) (hwsp : 0 < wsp) (hxsp : 0 < xsp) (hκ : 0 < κ)
    (R : Fin n → ℝ) (Rsp : ℝ) (hR : ∀ j, R j = κ * w j * x j) (hRsp : Rsp = κ * wsp * xsp) :
    xsp * (∑ j ∈ S, R j) / Rsp = obsBiomass w x / wsp := by
  sorry

/-- Theorem 3.2(1): with `r > 0`, sequencing efficiencies `w > 0`, spike-in
efficiency `w_sp > 0`, and the contrast ray `Δ^{(w)}` fixed up to positive scale
(`Π_{𝒢^⊥}(B W⁻¹) = κ Δ`, `κ > 0`): `B̃^{(w)} = w_sp B W⁻¹ = α̃ Δ + 𝟏 c̃ᵀ` with `α̃ > 0`, the spike-in
data obey `Q_ℳ θ = y_ℳ` (`y_S = w_sp / N_obs(S)`), and
`sgn(B̃^{(w)}_ij) = sgn(B_ij) = -sgn(A_ij)` for all `i, j`, with no dependence on `w` or `w_sp`. -/
theorem thm_3_2_1_calibration {m : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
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
  sorry

/-- Theorem 3.2(1), last sentence: the positive row scales `S_r` (the growth rates) are
unidentifiable from equilibria alone: `(S_r r, S_r A)` has the same normalized matrix and the same
equilibria as `(r, A)`. -/
theorem thm_3_2_1_rates (r : Fin n → ℝ) (hr : ∀ i, r i ≠ 0) (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) :
    normalized (gaugeR s r) (Matrix.of fun i j => s i * A i j) = normalized r A ∧
      ∀ x, IsEquilibrium (gaugeR s r) (Matrix.of fun i j => s i * A i j) x ↔
        IsEquilibrium r A x := by
  sorry

/-- Theorem 3.2(2), uniqueness: when `Q_ℳ θ = y_ℳ` holds with `α̃ ≠ 0`, the subset
`ℳ` determines `θ` uniquely iff `rank(Q_ℳ) = n + 1`; equivalently `rank(P^obs_ℳ) = n` and
`y_ℳ ∉ range(P^obs_ℳ)`; and then `m ≥ n + 1`. -/
theorem thm_3_2_2_rank {m : ℕ} (Δ : Matrix (Fin n) (Fin n) ℝ) (S : Fin m → Finset (Fin n))
    (P : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (c : Fin n → ℝ) (α : ℝ) (hα : α ≠ 0)
    (hsol : designQ Δ S P *ᵥ theta c α = y) :
    ({θ | designQ Δ S P *ᵥ θ = y}.Subsingleton ↔ (designQ Δ S P).rank = n + 1) ∧
      ((designQ Δ S P).rank = n + 1 ↔
        (designP P).rank = n ∧ y ∉ Set.range (designP P).mulVec) ∧
      ((designQ Δ S P).rank = n + 1 → n + 1 ≤ m) := by
  sorry

/-- Theorem 3.2(2), sign ambiguity: on the admissible calibration fiber
`{θ : Q_ℳ θ = y_ℳ, α̃ > 0, R θ > 0}` (with `R = Q_ℱ` the constraints `Ñ(S) > 0`), an entry
`B̃_ij(θ) = α̃ Δ_ij + c̃_j` affected by `ker Q_ℳ` is magnitude-unidentifiable, and it takes both strict
signs on the fiber if and only if the fiber meets the hyperplane `B̃_ij = 0`. -/
theorem thm_3_2_2_sign_ambiguity {m k : ℕ} (Q : Matrix (Fin m) (Fin n ⊕ Unit) ℝ) (y : Fin m → ℝ)
    (R : Matrix (Fin k) (Fin n ⊕ Unit) ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (hker : ∃ v, Q *ᵥ v = 0 ∧ fiberEntry Δ i j v ≠ 0) :
    ((calibFiber Q y R).Nonempty →
        ∃ θ₁ ∈ calibFiber Q y R, ∃ θ₂ ∈ calibFiber Q y R, fiberEntry Δ i j θ₁ ≠ fiberEntry Δ i j θ₂) ∧
      ((∃ θ₁ ∈ calibFiber Q y R, ∃ θ₂ ∈ calibFiber Q y R,
          fiberEntry Δ i j θ₁ < 0 ∧ 0 < fiberEntry Δ i j θ₂) ↔
        ∃ θ ∈ calibFiber Q y R, fiberEntry Δ i j θ = 0) := by
  sorry

/-- Theorem 3.2(2), last sentence, for the calibration consisting of all `n` monocultures: for
`B_comp = I + γ 𝟏𝟏ᵀ` (`n ≥ 2`, `γ > 0`) with any efficiencies `w > 0`, `w_sp > 0` and any positive
scale of the contrast ray, the design has rank `n < n + 1`, and for every family of observed nonempty
subsets `S_b` (constraints `Ñ(S_b) > 0` on the compositions of `B_comp`) every off-diagonal entry `B̃_ij`
takes both strict signs on the admissible fiber. -/
theorem thm_3_2_2_comp_example (hn : 2 ≤ n) (γ : ℝ) (hγ : 0 < γ) (w : Fin n → ℝ)
    (hw : ∀ j, 0 < w j) (wsp κ : ℝ) (hwsp : 0 < wsp) (hκ : 0 < κ) (Δ : Matrix (Fin n) (Fin n) ℝ)
    (hΔ : projPerp (biasMatrix (1 + γ • allOnes n) w) = κ • Δ) {k : ℕ}
    (T : Fin k → Finset (Fin n)) (hT : ∀ b, (T b).Nonempty) :
    (designQ Δ (fun a : Fin n => {a})
        (fun a => obsComposition w (fun l => if l = a then (1 + γ)⁻¹ else 0))).rank = n ∧
      ∀ i j : Fin n, i ≠ j →
        ∃ θ₁ ∈ calibFiber (designQ Δ (fun a : Fin n => {a})
            (fun a => obsComposition w (fun l => if l = a then (1 + γ)⁻¹ else 0)))
            (fun a => wsp / obsBiomass w (fun l => if l = a then (1 + γ)⁻¹ else 0))
            (designQ Δ T (fun b => obsComposition w (((1 + γ * (T b).card)⁻¹ : ℝ) • ind (T b)))),
          ∃ θ₂ ∈ calibFiber (designQ Δ (fun a : Fin n => {a})
            (fun a => obsComposition w (fun l => if l = a then (1 + γ)⁻¹ else 0)))
            (fun a => wsp / obsBiomass w (fun l => if l = a then (1 + γ)⁻¹ else 0))
            (designQ Δ T (fun b => obsComposition w (((1 + γ * (T b).card)⁻¹ : ℝ) • ind (T b)))),
          fiberEntry Δ i j θ₁ < 0 ∧ 0 < fiberEntry Δ i j θ₂ := by
  sorry

/-- Theorem 3.2(3), deterministic bound (3.3): for a full-column-rank design
`Q`, `θ̂_OLS - θ = Q⁺ η` for data `Q θ + η`, and the worst case of `‖Q⁺ η‖₂` over `‖η‖₂ ≤ σ` is
attained and equals `σ / σ_min(Q)`. -/
theorem thm_3_2_3_worst_case {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (Q : Matrix (Fin m) κ ℝ) (hQ : Q.rank = Fintype.card κ) (σ : ℝ) (hσ : 0 ≤ σ) :
    (∀ θ η, pinv Q *ᵥ (Q *ᵥ θ + η) - θ = pinv Q *ᵥ η) ∧
      IsGreatest {t | ∃ η : Fin m → ℝ, l2norm η ≤ σ ∧ t = l2norm (pinv Q *ᵥ η)} (σ / smin Q) := by
  sorry

/-- Theorem 3.2(3), Gauss–Markov formula (3.4): for noise with
`𝔼[η] = 0` and `Cov(η) = σ² I`, `𝔼‖Q⁺ η‖₂² = σ² tr((QᵀQ)⁻¹) ≥ σ² / σ_min(Q)²`. -/
theorem thm_3_2_3_gauss_markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (Q : Matrix (Fin m) κ ℝ) (hQ : Q.rank = Fintype.card κ) (η : Ω → Fin m → ℝ) (σ : ℝ)
    (hint : ∀ i j, Integrable (fun ω => η ω i * η ω j) μ)
    (hint1 : ∀ i, Integrable (fun ω => η ω i) μ)
    (hmean : ∀ i, ∫ ω, η ω i ∂μ = 0)
    (hcov : ∀ i j, ∫ ω, η ω i * η ω j ∂μ = if i = j then σ ^ 2 else 0) :
    ∫ ω, l2norm (pinv Q *ᵥ η ω) ^ 2 ∂μ = σ ^ 2 * ((Qᵀ * Q)⁻¹).trace ∧
      σ ^ 2 / smin Q ^ 2 ≤ σ ^ 2 * ((Qᵀ * Q)⁻¹).trace := by
  sorry

/-- Theorem 3.2(3), entrywise errors: for `B̃ = α̃ Δ + 𝟏 c̃ᵀ` and an estimate `θ̂`,
`|B̂_ij - B̃_ij| ≤ √(1 + Δ_ij²) ‖θ̂ - θ‖₂`, and the sign of `B̃_ij` is recovered whenever
`‖θ̂ - θ‖₂ < |B̃_ij| / √(1 + Δ_ij²)`. -/
theorem thm_3_2_3_entrywise (Δ : Matrix (Fin n) (Fin n) ℝ) (c c' : Fin n → ℝ) (α α' : ℝ)
    (i j : Fin n) :
    |gaugeB α' Δ c' i j - gaugeB α Δ c i j| ≤
        Real.sqrt (1 + Δ i j ^ 2) * l2norm (theta c' α' - theta c α) ∧
      (l2norm (theta c' α' - theta c α) < |gaugeB α Δ c i j| / Real.sqrt (1 + Δ i j ^ 2) →
        SignType.sign (gaugeB α' Δ c' i j) = SignType.sign (gaugeB α Δ c i j)) := by
  sorry

/-- Remark 3.3: with obligate cross-feeders (`r_i ≠ 0` of either sign),
`sgn(A_ij) = -sgn(r_i) sgn(B̃^{(w)}_ij)` for `B̃^{(w)} = w_sp B W⁻¹`, `B_ij = -A_ij / r_i`. (That
`B_SS x_S(S) = 𝟏_S` is unchanged is `setup_normalized`.) -/
theorem rem_3_3_obligate_sign (r : Fin n → ℝ) (hr : ∀ i, r i ≠ 0) (A : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) (wsp : ℝ) (hwsp : 0 < wsp) (i j : Fin n) :
    SignType.sign (A i j) =
      -SignType.sign (r i) * SignType.sign ((wsp • biasMatrix (normalized r A) w) i j) := by
  sorry

/-- Corollary 3.4 (3.5): let `Q_ℱ` (`N` rows, `d` columns) have full column rank with
`σ_min(Q_ℱ)/√N ≥ c₀ > 0`. Any `d`-row subset `ℳ*` maximizing `|det(Q_ℳ)|` satisfies
`σ_min(Q_ℳ*) ≥ σ_min(Q_ℱ) / √(N d) ≥ c₀ / √d`. -/
theorem cor_3_4_maxvol {N d : ℕ} (Q : Matrix (Fin N) (Fin d) ℝ) (hQ : Q.rank = d) (c0 : ℝ)
    (hc0 : 0 < c0) (hsmin : c0 ≤ smin Q / Real.sqrt N) (e : Fin d ↪ Fin N)
    (hmax : ∀ e' : Fin d ↪ Fin N, |(Q.submatrix e' id).det| ≤ |(Q.submatrix e id).det|) :
    smin Q / Real.sqrt (N * d) ≤ smin (Q.submatrix e id) ∧
      c0 / Real.sqrt d ≤ smin Q / Real.sqrt (N * d) := by
  sorry

/-- After Corollary 3.4, the absolute ceiling: on simplex rows,
`σ_min([P^obs_ℱ, δ̄_ℱ]) ≤ σ_min(P^obs_ℱ) ≤ ‖P^obs_ℱ‖_F / √n ≤ √(|ℱ| / n)`, which forces `c₀ ≤ 1/√n`. -/
theorem cor_3_4_ceiling {N : ℕ} (hn : 0 < n) (Δ : Matrix (Fin n) (Fin n) ℝ)
    (S : Fin N → Finset (Fin n)) (P : Fin N → Fin n → ℝ)
    (hP : ∀ a, (∀ j, 0 ≤ P a j) ∧ ∑ j, P a j = 1) :
    smin (designQ Δ S P) ≤ smin (designP P) ∧
      smin (designP P) ≤ Real.sqrt (∑ a, ∑ j, P a j ^ 2) / Real.sqrt n ∧
      Real.sqrt (∑ a, ∑ j, P a j ^ 2) / Real.sqrt n ≤ Real.sqrt (N / n) := by
  sorry

/-- After Corollary 3.4: `c₀` cannot be bounded below independently of the bias ratio. For `n = 3`,
`B = I₃` (equilibria `x(S) = 𝟏_S`) and `W = diag(L, L, 1)`, on any library of nonempty subsets (in
particular the complete 7-subset library) the design `[P^obs_ℱ, δ̄_ℱ]` built from
`Δ^{(w)} = Π_{𝒢^⊥}(B W⁻¹)` has `σ_min(Q_ℱ) → 0` as `L → ∞`. -/
theorem cor_3_4_bias_collapse {m : ℕ} (S : Fin m → Finset (Fin 3)) (hS : ∀ b, (S b).Nonempty) :
    Filter.Tendsto
      (fun L : ℝ => smin (designQ (projPerp (biasMatrix 1 ![L, L, 1])) S
        (fun b => obsComposition ![L, L, 1] (ind (S b)))))
      Filter.atTop (nhds 0) := by
  sorry

/-! ## §4 Measurement-bias invariance and pairwise-incompatibility certificates -/

/-- Theorem 4.1, the residual at `B_*`: for `z > 0`, `u, v ≥ 0`, `u + v > 0`, the
row-1 residual on `{1,2,3}` equals
`-(uv(u+v) + 6uvz + 2(u+v)z²) / (z(2z+u)(2z+v)(3z+u+v)) < 0`. -/
theorem thm_4_1_residual (z u v : ℝ) (hz : 0 < z) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
    (2 / (2 * z + u) + 2 / (2 * z + v) - 1 / z) - 3 / (3 * z + u + v) =
        -(u * v * (u + v) + 6 * u * v * z + 2 * (u + v) * z ^ 2) /
          (z * (2 * z + u) * (2 * z + v) * (3 * z + u + v)) ∧
      (2 / (2 * z + u) + 2 / (2 * z + v) - 1 / z) - 3 / (3 * z + u + v) < 0 := by
  sorry

/-- Theorem 4.1 at the diagonal matrix `B_* = diag(w₁, w₂, w₃)`, on the triple: the
equilibrium on `S` is `x_k(S) = 1/w_k` (`k ∈ S`); when `ρ_k = β_k / w_k` is not constant, no
pairwise matrix `B̂` satisfies `B̂_SS x̂^naive_S(S) = 𝟏_S` on all seven nonempty subsets. -/
theorem thm_4_1_diagonal (w β : Fin 3 → ℝ) (hw : ∀ k, 0 < w k) (hβ : ∀ k, 0 < β k)
    (hρ : ∃ k l, β k / w k ≠ β l / w l) :
    (∀ S : Finset (Fin 3),
      IsBEquilibrium (diagonal w) (fun k => if k ∈ S then (w k)⁻¹ else 0)) ∧
      ¬ ∃ Bh : Matrix (Fin 3) (Fin 3) ℝ, ∀ S : Finset (Fin 3), S.Nonempty → ∀ i ∈ S,
        (Bh *ᵥ naiveAbundance w β (fun k => if k ∈ S then (w k)⁻¹ else 0)) i = 1 := by
  sorry

/-- Theorem 4.1, genericity: on the triple, with fixed `w, β > 0` and `ρ` not
constant, there is a nonzero polynomial `P` in the entries of `B` that vanishes at every matrix `B`
whose seven principal blocks are nonsingular with positive solutions (the open feasible set) and
whose naive data allow a pairwise fit; so the naive data are inconsistent with every pairwise `B̂`
off the proper algebraic hypersurface `P = 0`. -/
theorem thm_4_1_generic (w β : Fin 3 → ℝ) (hw : ∀ k, 0 < w k) (hβ : ∀ k, 0 < β k)
    (hρ : ∃ k l, β k / w k ≠ β l / w l) :
    ∃ P : MvPolynomial (Fin 3 × Fin 3) ℝ, P ≠ 0 ∧
      ∀ B : Matrix (Fin 3) (Fin 3) ℝ,
        (∀ S : Finset (Fin 3), S.Nonempty →
          IsUnit (block B S).det ∧ ∀ i, 0 < ((block B S)⁻¹ *ᵥ fun _ => (1 : ℝ)) i) →
        (∃ Bh : Matrix (Fin 3) (Fin 3) ℝ, ∀ S : Finset (Fin 3), S.Nonempty → ∀ i ∈ S,
          (Bh *ᵥ naiveAbundance w β (blockSolution B S)) i = 1) →
        MvPolynomial.eval (fun ij => B ij.1 ij.2) P = 0 := by
  sorry

/-- Theorem 4.2(1): for every `B`, efficiencies `w > 0` and equilibrium `x(S) ≠ 0`
of `B`, `∑_j B^{(w)}_ij p^obs_j(S) = 1 / N_obs(S)` on `S`; `Δ^{(w)} = Π_{𝒢^⊥}(B^{(w)})` has vanishing
observed contrast `ℒ_ℱ^obs(Δ^{(w)}) = 0`, i.e. `d_ikᵀ p^obs(S) = 0` for co-occurring `i, k`; and the
pair contrasts obey the cocycle `d_ij + d_jk + d_ki = 0`. -/
theorem thm_4_2_1_invariance (B : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) :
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
  sorry

/-- Theorem 4.2(2): for a held-out feasible subset `S` (equilibrium `x` of `B` with
support `S`) with `B_SS` nonsingular and `𝟏ᵀ(B^{(w)}_SS)⁻¹ 𝟏 ≠ 0`, the system
`(Δ_{i,S} - Δ_{i₀,S}) p̂_S = 0` (`i ∈ S \ {i₀}`), `𝟏ᵀ p̂_S = 1` has the unique solution
`p̂_S = p^obs_S(S)`, for any representative `Δ = α Δ^{(w)} + 𝟏 cᵀ` (`α ≠ 0`) of the contrast ray. -/
theorem thm_4_2_2_prediction (B : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (hw : ∀ j, 0 < w j)
    (x : Fin n → ℝ) (hx : IsBEquilibrium B x) (S : Finset (Fin n)) (hS : ∀ i, 0 < x i ↔ i ∈ S)
    (i₀ : Fin n) (hi₀ : i₀ ∈ S) (hdet : IsUnit (block B S).det)
    (hone : ∑ i, ∑ j, (block (biasMatrix B w) S)⁻¹ i j ≠ 0) (α : ℝ) (hα : α ≠ 0)
    (c : Fin n → ℝ) (q : Fin n → ℝ) :
    ((∀ i ∈ S, i ≠ i₀ → ∑ j ∈ S, (gaugeB α (projPerp (biasMatrix B w)) c i j -
          gaugeB α (projPerp (biasMatrix B w)) c i₀ j) * q j = 0) ∧ ∑ j ∈ S, q j = 1) ↔
      ∀ j ∈ S, q j = obsComposition w x j := by
  sorry

/-- Theorem 4.2(3): every interaction sign is preserved,
`sgn(B^{(w)}_ij) = sgn(B_ij) = -sgn(A_ij)` for `B = -A_ij/r_i`, `r > 0`, `w > 0`. -/
theorem thm_4_2_3_signs (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (A : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) (i j : Fin n) :
    SignType.sign (biasMatrix (normalized r A) w i j) = SignType.sign (normalized r A i j) ∧
      SignType.sign (normalized r A i j) = -SignType.sign (A i j) := by
  sorry

/-- Lean-only check of the definition `contrastAdjoint`: `⟨(ℒ_ℱ)ᵀ λ, Δ⟩_F = ∑ λ_{S,i} (ℒ_ℱ Δ)_{S,i}`. -/
theorem contrastAdjoint_spec (F : Finset (Finset (Fin n))) (p : Finset (Fin n) → Fin n → ℝ)
    (lam : Finset (Fin n) → Fin n → ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ) :
    ∑ a, ∑ b, contrastAdjoint F p lam a b * Δ a b =
      ∑ S ∈ F.filter (fun S => 2 ≤ S.card), ∑ i ∈ S, lam S i * contrastEntry S (p S) Δ i := by
  sorry

/-- Theorem 4.3, the exact dual certificate (weak duality): if `(λ*, ν*)` is dual
feasible (`ν* ≥ 0`, `(ℒ)ᵀ λ* - diag(ν*) ∈ 𝒢`, `∑ σ |λ*| ≤ 1`), then no `Δ ∈ 𝒞_cmd` meets the
constraints at any level `t < 𝟏ᵀ ν*`. (Rational data are a special case.) -/
theorem thm_4_3_certificate (F : Finset (Finset (Fin n))) (p σ : Finset (Fin n) → Fin n → ℝ)
    (lam : Finset (Fin n) → Fin n → ℝ) (ν : Fin n → ℝ) (hdual : DualFeasible F p σ lam ν)
    (Δ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (hprimal : PrimalFeasible F p σ Δ t) :
    ∑ i, ν i ≤ t := by
  sorry

/-- Theorem 4.3, feasibility: for `n ≥ 2`, `Δ = n/(n-1) (I - 𝟏𝟏ᵀ/n)` lies in `𝒞_cmd`
(with `Δ_ii = 1`). -/
theorem thm_4_3_feasible (hn : 2 ≤ n) :
    InGaugePerp (((n : ℝ) / (n - 1)) • (1 - (n : ℝ)⁻¹ • allOnes n)) ∧
      ∀ i, (((n : ℝ) / (n - 1)) • (1 - (n : ℝ)⁻¹ • allOnes n)) i i = 1 := by
  sorry

/-- Theorem 4.3, strong duality (4.1)–(4.2): for `n ≥ 2` and tolerances
`σ > 0`, the primal minimum `t*_cmd` and the dual maximum are both attained and equal. -/
theorem thm_4_3_strong_duality (hn : 2 ≤ n) (F : Finset (Finset (Fin n)))
    (p σ : Finset (Fin n) → Fin n → ℝ) (hσ : ∀ S i, 0 < σ S i) :
    ∃ (Δ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (lam : Finset (Fin n) → Fin n → ℝ) (ν : Fin n → ℝ),
      PrimalFeasible F p σ Δ t ∧ DualFeasible F p σ lam ν ∧ t = ∑ i, ν i ∧
        (∀ Δ' t', PrimalFeasible F p σ Δ' t' → t ≤ t') ∧
        ∀ lam' ν', DualFeasible F p σ lam' ν' → ∑ i, ν' i ≤ ∑ i, ν i := by
  sorry

/-- Theorem 4.3, the Hölder margin: if `(λ*, ν*)` is a dual certificate for a rounded
design `p̃` with tolerances `σ_ℚ ≥ σ`, and `|(ℒ Δ - ℒ̃ Δ)_{S,i}| ≤ M_box L` whenever
`Δ ∈ 𝒢^⊥` and `‖Δ‖_∞ ≤ M_box` (`L` bounds `‖ℒ - ℒ̃‖_{∞→∞}` on `𝒢^⊥`), then every `Δ ∈ 𝒞_cmd`
with `‖Δ‖_∞ ≤ M_box` feasible for the unrounded design at level `t` has
`t ≥ 𝟏ᵀ ν* - M_box L ‖λ*‖₁`. -/
theorem thm_4_3_holder_margin (F : Finset (Finset (Fin n))) (p pt σ σQ : Finset (Fin n) → Fin n → ℝ)
    (hσQ : ∀ S i, σ S i ≤ σQ S i) (lam : Finset (Fin n) → Fin n → ℝ) (ν : Fin n → ℝ)
    (hdual : DualFeasible F pt σQ lam ν) (Mbox L : ℝ)
    (hL : ∀ Δ : Matrix (Fin n) (Fin n) ℝ, InGaugePerp Δ → (∀ a b, |Δ a b| ≤ Mbox) →
      ∀ S ∈ F, 2 ≤ S.card → ∀ i ∈ S,
        |contrastEntry S (p S) Δ i - contrastEntry S (pt S) Δ i| ≤ Mbox * L)
    (Δ : Matrix (Fin n) (Fin n) ℝ) (hbox : ∀ a b, |Δ a b| ≤ Mbox) (t : ℝ)
    (hprimal : PrimalFeasible F p σ Δ t) :
    ∑ i, ν i - Mbox * L * ∑ S ∈ F.filter (fun S => 2 ≤ S.card), ∑ i ∈ S, |lam S i| ≤ t := by
  sorry

/-- Theorem 4.3: up to positive scaling, `Δ = Π_{𝒢^⊥}(B) ∈ 𝒞_cmd` exactly when
`B_ii > n⁻¹ ∑_k B_ki` for all `i`; this is independent of bare self-regulation `B_ii > 0`:
`[[1,0],[5,1]]` has `B_ii > 0` and `Π(B)_11 = -2`, `[[-1,0],[-3,1]]` has `Π(B)_11 = 1` and `B_11 = -1`. -/
theorem thm_4_3_cmd_independence (B : Matrix (Fin n) (Fin n) ℝ) :
    ((∃ t : ℝ, 0 < t ∧ ∀ i, 1 ≤ (t • projPerp B) i i) ↔
        ∀ i, (n : ℝ)⁻¹ * ∑ k, B k i < B i i) ∧
      (∀ i, 0 < !![(1 : ℝ), 0; 5, 1] i i) ∧ projPerp !![(1 : ℝ), 0; 5, 1] 0 0 = -2 ∧
      projPerp !![(-1 : ℝ), 0; -3, 1] 0 0 = 1 ∧ !![(-1 : ℝ), 0; -3, 1] 0 0 = -1 := by
  sorry

/-- Theorem 4.3, last sentence: up to positive scaling, the unboxed cone `𝒞_cmd` is invariant
under every positive rescaling `Δ ↦ Δ W⁻¹`, whereas for every `n ≥ 2` and every fixed box cap
`M ≥ 1`, there exist `Δ ∈ 𝒞_cmd` with `|Δ_ab| ≤ M` and positive `w` such that no `s > 0` brings
`s Δ W⁻¹` back into `𝒞_cmd` under the box cap `M`. -/
theorem thm_4_3_box_not_invariant :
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
  sorry

/-- Theorem 4.4(1) (4.5): for a pair contrast `d_ik ∉ span{𝟏}` with
`d_ikᵀ u*_a = 0` (pairwise gLV, Theorem 4.2(1)), replicate halves `u_a⁽ʰ⁾ = u*_a + η_a⁽ʰ⁾` with
coordinates summing to 1, `D_⊥ = Q_⊥ᵀ D_rep Q_⊥ ≻ 0`, and any whitening `W` with
`Wᵀ D_⊥ W = I` (e.g. `W = D_⊥^{-1/2}`): `Λ_cross = λ_min(Wᵀ Q_⊥ᵀ G̃_cross Q_⊥ W)` obeys
`Λ_cross ≤ dᵀ G_cross d / dᵀ D_rep d = ∑ e⁽¹⁾e⁽²⁾ / (½ ∑ (e⁽¹⁾ - e⁽²⁾)²) = ½(∑ u_a² / ∑ v_a² - 1)`,
with `e⁽ʰ⁾_a = dᵀ η_a⁽ʰ⁾`, `u_a = (e⁽¹⁾_a + e⁽²⁾_a)/√2`, `v_a = (e⁽¹⁾_a - e⁽²⁾_a)/√2`. -/
theorem thm_4_4_1_rayleigh {m q : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (Qp : Matrix (Fin q) (Fin (q - 1)) ℝ) (hQo : Qpᵀ * Qp = 1) (hQ1 : Qpᵀ *ᵥ ones q = 0)
    (ustar η₁ η₂ : Fin m → Fin q → ℝ)
    (hsum1 : ∀ a, ∑ j, (ustar a + η₁ a) j = 1) (hsum2 : ∀ a, ∑ j, (ustar a + η₂ a) j = 1)
    (d : Fin q → ℝ) (hd : ∀ a, d ⬝ᵥ ustar a = 0) (hd1 : ∀ t : ℝ, d ≠ t • ones q)
    (hD : (Qpᵀ * gramRep (ustar + η₁) (ustar + η₂) * Qp).PosDef)
    (W : Matrix (Fin (q - 1)) (Fin (q - 1)) ℝ)
    (hW : Wᵀ * (Qpᵀ * gramRep (ustar + η₁) (ustar + η₂) * Qp) * W = 1) :
    lamMin (Wᵀ * (Qpᵀ * schurCross (ustar + η₁) (ustar + η₂) * Qp) * W) ≤
        (d ⬝ᵥ (gramCross (ustar + η₁) (ustar + η₂) *ᵥ d)) /
          (d ⬝ᵥ (gramRep (ustar + η₁) (ustar + η₂) *ᵥ d)) ∧
      (d ⬝ᵥ (gramCross (ustar + η₁) (ustar + η₂) *ᵥ d)) /
          (d ⬝ᵥ (gramRep (ustar + η₁) (ustar + η₂) *ᵥ d)) =
        (∑ a, (d ⬝ᵥ η₁ a) * (d ⬝ᵥ η₂ a)) / ((1 / 2) * ∑ a, (d ⬝ᵥ η₁ a - d ⬝ᵥ η₂ a) ^ 2) ∧
      (∑ a, (d ⬝ᵥ η₁ a) * (d ⬝ᵥ η₂ a)) / ((1 / 2) * ∑ a, (d ⬝ᵥ η₁ a - d ⬝ᵥ η₂ a) ^ 2) =
        (1 / 2) * ((∑ a, ((d ⬝ᵥ η₁ a + d ⬝ᵥ η₂ a) / Real.sqrt 2) ^ 2) /
          (∑ a, ((d ⬝ᵥ η₁ a - d ⬝ᵥ η₂ a) / Real.sqrt 2) ^ 2) - 1) := by
  sorry

end SimplexGauge
