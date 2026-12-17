-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SimplexGauge.Defs.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Matrix
open scoped Matrix

namespace SimplexGauge
public section
variable {n : ℕ}

theorem phi_denominator {α : ℝ} {c x : Fin n → ℝ} (hD : 0 < α + c ⬝ᵥ x) :
    1 - c ⬝ᵥ phi α c x = α / (α + c ⬝ᵥ x) := by
  rw [phi, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

theorem phiInv_denominator {α : ℝ} {c y : Fin n → ℝ} (hD : 0 < 1 - c ⬝ᵥ y) :
    α + c ⬝ᵥ phiInv α c y = α / (1 - c ⬝ᵥ y) := by
  rw [phiInv, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

theorem phiInv_maps {α : ℝ} (hα : 0 < α) (c : Fin n → ℝ) :
    Set.MapsTo (phiInv α c) (domDt c) (domD α c) := by
  intro y hy
  exact ⟨fun i => mul_nonneg (div_pos hα hy.2).le (hy.1 i),
    (phiInv_denominator hy.2).symm ▸ div_pos hα hy.2⟩

theorem thm_2_1_phi_bijective_proof (α : ℝ) (hα : 0 < α) (c : Fin n → ℝ) :
    Set.BijOn (phi α c) (domD α c) (domDt c) ∧
      Set.InvOn (phiInv α c) (phi α c) (domD α c) (domDt c) := by
  have hmap : Set.MapsTo (phi α c) (domD α c) (domDt c) := by
    intro x hx
    refine ⟨fun i => mul_nonneg (inv_pos.mpr hx.2).le (hx.1 i), ?_⟩
    rw [phi_denominator hx.2]
    exact div_pos hα hx.2
  have hinv : Set.InvOn (phiInv α c) (phi α c) (domD α c) (domDt c) := by
    constructor
    · intro x hx
      rw [phiInv, phi_denominator hx.2, phi, smul_smul]
      have hd := hx.2
      rw [show α / (α / (α + c ⬝ᵥ x)) * (α + c ⬝ᵥ x)⁻¹ = 1 by field_simp, one_smul]
    · intro y hy
      rw [phi, phiInv_denominator hy.2, phiInv, smul_smul,
        inv_mul_cancel₀ (div_pos hα hy.2).ne', one_smul]
  exact ⟨hinv.bijOn hmap (phiInv_maps hα c), hinv⟩

theorem gaugeA_apply_mulVec (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (s c x : Fin n → ℝ) (i : Fin n) :
    (gaugeA α s r c A *ᵥ x) i = s i * (α * (A *ᵥ x) i - r i * (c ⬝ᵥ x)) := by
  simp only [mulVec, dotProduct, gaugeA, Matrix.of_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem thm_2_1_identity_proof (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (hα : 0 < α)
    (s c : Fin n → ℝ) (hs : ∀ i, 0 < s i) (x : Fin n → ℝ) (hx : x ∈ domD α c) :
    gaugeR s r + gaugeA α s r c A *ᵥ phi α c x =
      (α / (α + c ⬝ᵥ x)) • gaugeR s (r + A *ᵥ x) := by
  have _positive := And.intro hα hs
  have hd := hx.2
  funext i
  rw [phi, mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    gaugeA_apply_mulVec, smul_eq_mul, smul_eq_mul]
  simp only [gaugeR, Pi.add_apply]
  field_simp
  ring

theorem thm_2_1_normalized_proof (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (s c : Fin n → ℝ) (hs : ∀ i, 0 < s i) :
    normalized (gaugeR s r) (gaugeA α s r c A) = gaugeB α (normalized r A) c := by
  ext i j
  simp only [normalized, Matrix.of_apply, gaugeR, gaugeA, gaugeB]
  have hi := hr i
  have hsi := hs i
  field_simp
  ring

theorem phi_support {α : ℝ} {c x : Fin n → ℝ} (hD : 0 < α + c ⬝ᵥ x) (i : Fin n) :
    phi α c x i ≠ 0 ↔ x i ≠ 0 := by
  simp [phi, hD.ne']

theorem phi_composition {α : ℝ} {c x : Fin n → ℝ} (hD : 0 < α + c ⬝ᵥ x) :
    composition (phi α c x) = composition x := by
  simp only [composition, phi, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, smul_smul]
  rw [_root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel₀ hD.ne', mul_one]

theorem phi_growth {α : ℝ} {s c x : Fin n → ℝ}
    (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hα : 0 < α) (hs : ∀ i, 0 < s i) (hx : x ∈ domD α c) (i : Fin n) :
    growth (gaugeR s r) (gaugeA α s r c A) (phi α c x) i =
      α * s i / (α + c ⬝ᵥ x) * growth r A x i := by
  have h := congrFun (thm_2_1_identity_proof r A α hα s c hs x hx) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  unfold growth
  rw [h]
  simp only [gaugeR, Pi.add_apply]
  ring

theorem phi_sign {α : ℝ} {s c x : Fin n → ℝ}
    (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hα : 0 < α) (hs : ∀ i, 0 < s i) (hx : x ∈ domD α c) (i : Fin n) :
    SignType.sign (growth (gaugeR s r) (gaugeA α s r c A) (phi α c x) i) =
      SignType.sign (growth r A x i) := by
  rw [phi_growth r A hα hs hx, sign_mul, sign_pos (div_pos (mul_pos hα (hs i)) hx.2),
    one_mul]

theorem phi_equilibrium_iff {α : ℝ} {s c x : Fin n → ℝ}
    (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hα : 0 < α) (hs : ∀ i, 0 < s i) (hx : x ∈ domD α c) :
    IsEquilibrium r A x ↔ IsEquilibrium (gaugeR s r) (gaugeA α s r c A) (phi α c x) := by
  have hy := (thm_2_1_phi_bijective_proof α hα c).1.mapsTo hx
  have hzero (i : Fin n) :
      growth (gaugeR s r) (gaugeA α s r c A) (phi α c x) i = 0 ↔ growth r A x i = 0 := by
    rw [← sign_eq_zero_iff, phi_sign r A hα hs hx, sign_eq_zero_iff]
  exact ⟨fun he => ⟨hy.1, fun i hi => (hzero i).mpr (he.2 i ((phi_support hx.2 i).mp hi))⟩,
    fun he => ⟨hx.1, fun i hi => (hzero i).mp (he.2 i ((phi_support hx.2 i).mpr hi))⟩⟩

theorem phi_saturation_iff {α : ℝ} {s c x : Fin n → ℝ}
    (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hα : 0 < α) (hs : ∀ i, 0 < s i) (hx : x ∈ domD α c) :
    IsSaturated r A x ↔ IsSaturated (gaugeR s r) (gaugeA α s r c A) (phi α c x) := by
  have hzero (i : Fin n) : phi α c x i = 0 ↔ x i = 0 := not_iff_not.mp (phi_support hx.2 i)
  have hle (i : Fin n) :
      growth (gaugeR s r) (gaugeA α s r c A) (phi α c x) i ≤ 0 ↔ growth r A x i ≤ 0 := by
    rw [← sign_nonpos_iff, phi_sign r A hα hs hx, sign_nonpos_iff]
  simp only [IsSaturated, ← phi_equilibrium_iff r A hα hs hx, hzero, hle]

theorem thm_2_1_equilibrium_map_proof (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (hα : 0 < α) (s c : Fin n → ℝ) (hs : ∀ i, 0 < s i) (x : Fin n → ℝ)
    (hx : IsEquilibrium r A x) (hD : 0 < α + c ⬝ᵥ x) :
    IsEquilibrium (gaugeR s r) (gaugeA α s r c A) (phi α c x) ∧ phi α c x ∈ domDt c ∧
      (∀ i, phi α c x i ≠ 0 ↔ x i ≠ 0) ∧ composition (phi α c x) = composition x ∧
      (∀ l, growth (gaugeR s r) (gaugeA α s r c A) (phi α c x) l =
        α * s l / (α + c ⬝ᵥ x) * growth r A x l) ∧
      (∀ l, SignType.sign (growth (gaugeR s r) (gaugeA α s r c A) (phi α c x) l) =
        SignType.sign (growth r A x l)) ∧
      (IsSaturated r A x ↔ IsSaturated (gaugeR s r) (gaugeA α s r c A) (phi α c x)) := by
  have hd : x ∈ domD α c := ⟨hx.1, hD⟩
  exact ⟨(phi_equilibrium_iff r A hα hs hd).mp hx,
    (thm_2_1_phi_bijective_proof α hα c).1.mapsTo hd, phi_support hD, phi_composition hD,
    phi_growth r A hα hs hd, phi_sign r A hα hs hd, phi_saturation_iff r A hα hs hd⟩

theorem thm_2_1_bijection_iff_proof (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (hα : 0 < α)
    (s c : Fin n → ℝ) (hs : ∀ i, 0 < s i) :
    GaugeBijection r A α s c ↔ TwoSidedAdmissible r A α s c := by
  obtain ⟨hbij, hinv⟩ := thm_2_1_phi_bijective_proof α hα c
  constructor
  · intro h
    refine ⟨h.1, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := h.2.2.1.surjOn hy
    exact (hbij.mapsTo ⟨hx.1, h.1 x hx⟩).2
  · rintro ⟨hfor, hback⟩
    have hD (x) (hx : IsEquilibrium r A x) : x ∈ domD α c := ⟨hx.1, hfor x hx⟩
    have hDt (y) (hy : IsEquilibrium (gaugeR s r) (gaugeA α s r c A) y) : y ∈ domDt c :=
      ⟨hy.1, hback y hy⟩
    have hpre (y) (hy : IsEquilibrium (gaugeR s r) (gaugeA α s r c A) y) :
        IsEquilibrium r A (phiInv α c y) := by
      apply (phi_equilibrium_iff r A hα hs (phiInv_maps hα c (hDt y hy))).mpr
      rwa [hinv.2 (hDt y hy)]
    refine ⟨hfor, ?_, ?_, ?_⟩
    · intro x hx
      exact ⟨phi_support (hfor x hx), phi_composition (hfor x hx), phi_sign r A hα hs (hD x hx)⟩
    · refine (hinv.mono (fun x => hD x) (fun y => hDt y)).bijOn ?_ ?_
      · exact fun x hx => (phi_equilibrium_iff r A hα hs (hD x hx)).mp hx
      · exact fun y hy => hpre y hy
    · refine (hinv.mono (fun x hx => hD x hx.1) (fun y hy => hDt y hy.1)).bijOn ?_ ?_
      · exact fun x hx => (phi_saturation_iff r A hα hs (hD x hx.1)).mp hx
      · intro y hy
        apply (phi_saturation_iff r A hα hs (phiInv_maps hα c (hDt y hy.1))).mpr
        rwa [hinv.2 (hDt y hy.1)]

end
end SimplexGauge
