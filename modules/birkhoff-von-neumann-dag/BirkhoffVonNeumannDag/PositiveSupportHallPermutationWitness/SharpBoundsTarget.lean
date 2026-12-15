import BirkhoffVonNeumannDag.Specs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Positivity

namespace BirkhoffVonNeumannDag.PositiveSupportHallPermutationWitness

open Finset

theorem pos_support_hall_perm_ok : Specs.PositiveSupportHallPermutationWitnessSpec := by
  classical
  intro n c M _ hc hM hrow hcol
  let support (i : Fin n) := univ.filter fun j => 0 < M i j
  have hh (s : Finset (Fin n)) : s.card ≤ (s.biUnion support).card := by
    let t := s.biUnion support
    have hzero (i) (hi : i ∈ s) (j) (hj : j ∉ t) : M i j = 0 :=
      le_antisymm (le_of_not_gt fun h =>
        hj (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, h⟩⟩)) (hM _ _)
    have hm : (s.card : ℝ) * c ≤ (t.card : ℝ) * c := calc
      (s.card : ℝ) * c = ∑ i ∈ s, ∑ j : Fin n, M i j := by
        simp only [hrow, sum_const, nsmul_eq_mul]
      _ = ∑ i ∈ s, ∑ j ∈ t, M i j := by
        exact sum_congr rfl fun i hi =>
          (sum_subset (subset_univ t) fun j _ hj => hzero i hi j hj).symm
      _ = ∑ j ∈ t, ∑ i ∈ s, M i j := sum_comm
      _ ≤ ∑ j ∈ t, ∑ i : Fin n, M i j :=
        sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => hM i j
      _ = _ := by simp only [hcol, sum_const, nsmul_eq_mul]
    exact_mod_cast (le_of_mul_le_mul_right hm hc)
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' support).mp hh
  have hbij : Function.Bijective f := (Finite.injective_iff_bijective).mp hf
  exact ⟨Equiv.ofBijective f hbij, fun i => (mem_filter.mp (hmem i)).2⟩

#print axioms pos_support_hall_perm_ok
end BirkhoffVonNeumannDag.PositiveSupportHallPermutationWitness
