import GaleRyserRealizationDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace GaleRyserRealizationDag.BinaryMatrixImpliesConjugateMajorizationWitness


theorem bin_mat_conj_maj_ok : GaleRyserRealizationDag.Specs.BinaryMatrixImpliesConjugateMajorizationWitnessSpec := by
  classical
  intro m n r c M h01 hrow hcol
  constructor
  · simp only [← hrow, ← hcol]
    exact Finset.sum_comm
  · intro K hK
    let S := Finset.univ.filter (fun i : Fin m => i.val < K)
    have hS : S.card ≤ K := by
      rw [← Finset.card_range K]
      apply Finset.card_le_card_of_injOn Fin.val
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · exact Fin.val_injective.injOn
    change (∑ i ∈ S, r i) ≤ _
    simp only [← hrow]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    apply le_min
    · rw [← hcol]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    · calc
        _ ≤ ∑ _i ∈ S, (1 : ℕ) :=
          Finset.sum_le_sum (fun i _ => by rcases h01 i j with h | h <;> simp [h])
        _ ≤ K := by simpa using hS

end GaleRyserRealizationDag.BinaryMatrixImpliesConjugateMajorizationWitness
