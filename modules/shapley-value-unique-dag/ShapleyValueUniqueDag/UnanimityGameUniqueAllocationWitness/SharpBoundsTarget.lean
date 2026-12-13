import ShapleyValueUniqueDag.Specs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace ShapleyValueUniqueDag.UnanimityGameUniqueAllocationWitness


theorem unanimity_unique_alloc_ok : ShapleyValueUniqueDag.Specs.UnanimityGameUniqueAllocationWitnessSpec := by
  classical
  intro n T ψ hn hT efficiency symmetric zero u i
  have hnull (j : Fin n) (hj : j ∉ T) : ψ u j = 0 := by
    apply zero
    intro S
    have h : T ⊆ insert j S ↔ T ⊆ S := by
      constructor
      · intro h k hk
        exact (Finset.mem_insert.mp (h hk)).resolve_left (fun he => hj (he ▸ hk))
      · exact fun h k hk => Finset.mem_insert_of_mem (h hk)
    simp only [u, h]
  by_cases hi : i ∈ T
  · have hsym (j : Fin n) (hj : j ∈ T) : ψ u j = ψ u i := by
      by_cases hji : j = i
      · subst j
        rfl
      · apply symmetric
        intro S hjS hiS
        have hleft : ¬ T ⊆ insert j S := fun h =>
          (Finset.mem_insert.mp (h hi)).elim (fun he => hji he.symm) hiS
        have hright : ¬ T ⊆ insert i S := fun h =>
          (Finset.mem_insert.mp (h hj)).elim hji hjS
        simp only [u, hleft, hright, ite_false]
    have he := efficiency u (by simp [u, hT.ne_empty])
    have hu : u Finset.univ = 1 := by simp [u]
    rw [hu] at he
    have hSum : (∑ j : Fin n, ψ u j) = (T.card : ℝ) * ψ u i := by
      calc
        _ = ∑ j ∈ T, ψ u j :=
          (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hnull j hj)).symm
        _ = _ := by
          rw [Finset.sum_congr rfl (fun j hj => hsym j hj)]
          simp [nsmul_eq_mul]
    have ht : 0 < (T.card : ℝ) := by exact_mod_cast hT.card_pos
    rw [ite_eq_left hi]
    apply (eq_div_iff ht.ne').mpr
    rw [mul_comm, ← hSum, he]
  · simp only [hi, ite_false]
    exact hnull i hi

end ShapleyValueUniqueDag.UnanimityGameUniqueAllocationWitness
