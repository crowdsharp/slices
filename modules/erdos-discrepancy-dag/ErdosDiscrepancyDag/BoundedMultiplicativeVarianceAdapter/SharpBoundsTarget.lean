import ErdosDiscrepancyDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace ErdosDiscrepancyDag.BoundedMultiplicativeVarianceAdapter

theorem bounded_mult_variance_ok : ErdosDiscrepancyDag.Specs.BoundedMultiplicativeVarianceAdapterSpec := by
  classical
  intro g B hg hbound
  by_contra hnone
  have hone (j : ℕ) (hj : 1 ≤ j) : g j = 1 := by
    rcases hg.1 j hj with h | h
    · exact h
    · by_cases he : j = 1
      · simpa only [he] using hg.2.1
      · exact (hnone (Or.inr ⟨j, by omega, h⟩)).elim
  have hs : (∑ j ∈ Finset.Icc 1 (B + 1), g j) = (B : ℤ) + 1 := by
    calc
      _ = ∑ _j ∈ Finset.Icc 1 (B + 1), (1 : ℤ) :=
        Finset.sum_congr rfl (fun j hj => hone j (Finset.mem_Icc.mp hj).1)
      _ = _ := by simp [Nat.card_Icc]
  have bad := hbound (B + 1) (by omega)
  rw [hs, abs_of_nonneg (by omega)] at bad
  omega

end ErdosDiscrepancyDag.BoundedMultiplicativeVarianceAdapter
