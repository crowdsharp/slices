import CollatzWielandtPerronDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped Classical

namespace CollatzWielandtPerronDag.LeftPerronInnerProductBalanceAdapter


theorem left_perron_balance_ok : CollatzWielandtPerronDag.Specs.LeftPerronInnerProductBalanceAdapterSpec := by
  intro n A u x ρ hn hpos hleft
  refine ⟨Finset.sum_pos (fun i _ => mul_pos (hpos i).1 (hpos i).2)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩, ?_⟩
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, (u i * A i j) * x j := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ j : Fin n, (∑ i : Fin n, u i * A i j) * x j := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by rw [Finset.mul_sum]; simp only [hleft, mul_assoc]

end CollatzWielandtPerronDag.LeftPerronInnerProductBalanceAdapter
