import ChowlaLiouvilleDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace ChowlaLiouvilleDag.UnitOrLargerEpsilonChowlaEliminator


theorem eps_ge1_chowla_ok : ChowlaLiouvilleDag.Specs.UnitOrLargerEpsilonChowlaEliminatorSpec := by
  intro k _ h _ eps heps
  refine ⟨0, ?_⟩
  intro N _
  have oneSign (n : ℕ) (hn : 0 < n) : |Specs.liouvilleSign n| = 1 := by
    rw [Specs.liouvilleSign, ite_eq_right hn.ne']
    split_ifs <;> simp
  have hproduct (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      |∏ i : Fin k, Specs.liouvilleSign (n + h i)| = 1 := by
    rw [Finset.abs_prod]
    have hp : ∀ i : Fin k, 0 < n + h i := fun _ => (Finset.mem_Icc.mp hn).1.trans (Nat.le_add_right _ _)
    simp [oneSign, hp]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, |∏ i : Fin k, Specs.liouvilleSign (n + h i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = (N : ℝ) := by
      rw [Finset.sum_congr rfl (fun n hn => hproduct n hn)]
      simp
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right heps (Nat.cast_nonneg N)

end ChowlaLiouvilleDag.UnitOrLargerEpsilonChowlaEliminator
