import HlpMajorizationDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace HlpMajorizationDag.DoublyStochasticProductClosureAdapter

theorem ds_product_closure_ok : Specs.DoublyStochasticProductClosureAdapterSpec := by
  intro n A B hnonneg hrow hcol
  refine ⟨fun i j => Finset.sum_nonneg fun k _ =>
    mul_nonneg (hnonneg i k).1 (hnonneg k j).2, ?_, ?_⟩
  · intro i
    calc
      (∑ j : Fin n, ∑ k : Fin n, A i k * B k j) =
          ∑ k : Fin n, ∑ j : Fin n, A i k * B k j := Finset.sum_comm
      _ = ∑ k : Fin n, A i k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.mul_sum, (hrow k).2, mul_one]
      _ = 1 := (hrow i).1
  · intro j
    calc
      (∑ i : Fin n, ∑ k : Fin n, A i k * B k j) =
          ∑ k : Fin n, ∑ i : Fin n, A i k * B k j := Finset.sum_comm
      _ = ∑ k : Fin n, B k j := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.sum_mul, (hcol k).1, one_mul]
      _ = 1 := (hcol j).2

end HlpMajorizationDag.DoublyStochasticProductClosureAdapter

#print axioms HlpMajorizationDag.DoublyStochasticProductClosureAdapter.ds_product_closure_ok
