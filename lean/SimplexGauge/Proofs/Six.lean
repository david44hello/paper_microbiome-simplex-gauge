-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SimplexGauge.Defs.Basic
import SimplexGauge.Proofs.Monoculture
import Mathlib.Tactic.NormNum

open Matrix
open scoped Matrix

namespace SimplexGauge
public section
variable {n : ℕ}

namespace Six

theorem nonempty_subsets :
    Finset.univ.filter (fun S : Finset (Fin 6) => S.Nonempty) =
      Finset.univ.erase (∅ : Finset (Fin 6)) := by
  ext
  simp [Finset.nonempty_iff_ne_empty]

/-- Each absent index can be paired with every nonempty subset of the
other five indices. -/
theorem absent_indices :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 6) => S.Nonempty),
        (Finset.univ \ S).card) = 186 := by
  let T := Finset.univ.filter (fun S : Finset (Fin 6) => S.Nonempty)
  have hsets (i : Fin 6) :
      T.filter (fun S => i ∉ S) = (Finset.univ.erase i).powerset.erase ∅ := by
    ext S
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      Finset.mem_powerset, Finset.nonempty_iff_ne_empty]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro hi j hj
      exact Finset.mem_erase.mpr ⟨fun h => hi (h ▸ hj), Finset.mem_univ _⟩
    · intro h hi
      exact (Finset.mem_erase.mp (h hi)).1 rfl
  have hcard (i : Fin 6) : (T.filter (fun S => i ∉ S)).card = 31 := by
    rw [hsets, Finset.card_erase_of_mem (by simp), Finset.card_powerset,
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  have hdiff (S : Finset (Fin 6)) :
      (Finset.univ \ S).card = ∑ i : Fin 6, if i ∉ S then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [Finset.sdiff_eq_filter]
  calc
    _ = ∑ S ∈ T, ∑ i : Fin 6, if i ∉ S then 1 else 0 :=
      Finset.sum_congr rfl fun S _ => hdiff S
    _ = ∑ _ : Fin 6, 31 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      simp [hcard]
    _ = 186 := by norm_num

end Six

theorem sec2_rational_check_n6_proof :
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
  obtain ⟨hadm, _, hoff, _, heig, hcenter, hdiag⟩ :=
    thm_3_1_2_competitive_proof (n := 6) (by norm_num) (1 / 4) (by norm_num) (7 / 5)
      (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, hadm, ?_, Six.absent_indices⟩
  · intro i j hij
    convert And.intro (hoff i j hij).1 (hoff i j hij).2.1 using 1 <;> norm_num
  · convert Uniform.constant_eigenvector (n := 6) 1 (1 / 4) using 1 <;> norm_num
  · convert heig using 1
    norm_num
  · intro v hv
    exact ⟨by simpa using Uniform.centered_action 1 (1 / 4) v hv, hcenter v hv⟩
  · intro i
    rw [hdiag]
    norm_num
  · rw [Six.nonempty_subsets, Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num

end
end SimplexGauge
