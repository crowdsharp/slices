import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Order-32 Permutation Maximum Distinct Displacement Vectors (max_{π ∈ S₃₂} |Δ(π)| ≥ C, Target 496) (`costas-order32-distinct-displacement-count`):
    Maximum verified count C of distinct pairwise displacement vectors among bijections on Fin 32. -/
def CostasOrder32DistinctDisplacementCountBound (C : ℝ) : Prop :=
  ∃ π : Fin 32 → Fin 32,
    Function.Bijective π ∧
    C ≤ (((Finset.univ.filter (fun ij : Fin 32 × Fin 32 => ij.1 < ij.2)).image
      (fun ij => (ij.2.val - ij.1.val, (π ij.2 : ℤ) - (π ij.1 : ℤ)))).card : ℝ)

end SharpBounds

namespace SharpBounds
private def permValues : Array (Fin 32) := #[21, 27, 29, 9, 23, 7, 12, 24, 28, 19, 16, 15, 25, 18, 26, 8, 2, 0, 20, 6, 22, 17, 5, 1, 10, 13, 14, 4, 11, 3, 30, 31]
private def chosen (i : Fin 32) : Fin 32 := permValues[i.val]?.getD 0
private def widths : Array ℕ := #[30, 30, 29, 28, 26, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
private def ix (n : ℕ) : Fin 32 := ⟨n%32,Nat.mod_lt _ (by decide)⟩
private def shifted (h : ℕ) : Finset ℤ :=
  (Finset.range (31-h)).image fun i =>
    (((chosen (ix (i+h+1))).val : ℤ) - ((chosen (ix i)).val : ℤ))
private def layer (h : ℕ) : Finset (ℕ × ℤ) :=
  (shifted h).image fun z => (h+1,z)

set_option maxRecDepth 4096 in
theorem target_bound : CostasOrder32DistinctDisplacementCountBound (494) := by
  classical
  have hinj : Function.Injective chosen := by decide
  refine ⟨chosen, (Finite.injective_iff_bijective).mp hinj, ?_⟩
  let D := (Finset.range 31).biUnion layer
  have incl : D ⊆ ((Finset.univ.filter (fun ij : Fin 32 × Fin 32 => ij.1 < ij.2)).image
      (fun ij => (ij.2.val - ij.1.val, (chosen ij.2 : ℤ) - (chosen ij.1 : ℤ)))) := by
    intro w hw
    obtain ⟨h,hh,hw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have h₁ := Finset.mem_range.mp hh
    have h₂ := Finset.mem_range.mp hi
    have a : i < 32 := by omega
    have b : i+h+1 < 32 := by omega
    refine Finset.mem_image.mpr ⟨(ix i,ix (i+h+1)),?_,?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change i % 32 < (i+h+1)%32
      rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]; omega
    · apply Prod.ext
      · change (i+h+1)%32 - i%32 = h+1
        rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]; omega
      · rfl
  have disj : (↑(Finset.range 31) : Set ℕ).PairwiseDisjoint layer := by
    intro a _ b _ hne
    apply Finset.disjoint_left.mpr
    intro t ha hb
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w,_,e⟩ := Finset.mem_image.mp hb
    have eq := congrArg Prod.fst e
    change b+1=a+1 at eq
    omega
  have rowSize (h : ℕ) : (layer h).card = (shifted h).card :=
    Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)
  have checks : ∀ h : Fin 31, (shifted h.val).card = widths[h.val]?.getD 0 := by
    intro h
    fin_cases h <;> decide
  have total : D.card = 494 := by
    rw [Finset.card_biUnion disj]
    simp only [rowSize]
    calc
      _ = ∑ i ∈ Finset.range 31, widths[i]?.getD 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact checks ⟨i,Finset.mem_range.mp hi⟩
      _ = 494 := by decide
  have h := Finset.card_le_card incl
  rw [total] at h
  exact_mod_cast h
end SharpBounds

#print axioms SharpBounds.target_bound
