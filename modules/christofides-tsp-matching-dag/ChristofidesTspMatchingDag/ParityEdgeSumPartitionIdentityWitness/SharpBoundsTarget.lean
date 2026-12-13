import ChristofidesTspMatchingDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

open scoped Classical

namespace ChristofidesTspMatchingDag.ParityEdgeSumPartitionIdentityWitness


theorem parity_edge_sum_id_ok : ChristofidesTspMatchingDag.Specs.ParityEdgeSumPartitionIdentityWitnessSpec := by
  intro k w
  let even (r : Fin (k + 1)) : Fin (2 * (k + 1)) := ⟨2 * r.val, by omega⟩
  let odd (r : Fin (k + 1)) : Fin (2 * (k + 1)) := ⟨2 * r.val + 1, by omega⟩
  -- The parity equivalence is adapted from CrowdSharp record #2046.
  let e : Fin (k + 1) ⊕ Fin (k + 1) ≃ Fin (2 * (k + 1)) :=
    { toFun := Sum.elim even odd
      invFun := fun i => if i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩
        else Sum.inr ⟨i.val / 2, by omega⟩
      left_inv := by
        rintro (r | r) <;> simp [even, odd, Fin.ext_iff]; omega
      right_inv := by
        intro i
        by_cases h : i.val % 2 = 0 <;>
          simp only [h, ite_true, ite_false, Sum.elim_inl, Sum.elim_inr] <;>
          apply Fin.ext <;> dsimp [even, odd] <;> omega }
  have hs := e.sum_comp w
  rw [Fintype.sum_sum_type] at hs
  change (∑ r, w (even r)) + (∑ r, w (odd r)) = (∑ i, w i) at hs
  change (∑ r : Fin (k + 1), w ⟨(2 * r.val) % _, _⟩) +
    (∑ r : Fin (k + 1), w ⟨(2 * r.val + 1) % _, _⟩) = _
  convert hs using 2 <;> apply Finset.sum_congr rfl <;> intro r _ <;> congr 1 <;>
    apply Fin.ext <;> dsimp [even, odd] <;> rw [Nat.mod_eq_of_lt (by omega)]

end ChristofidesTspMatchingDag.ParityEdgeSumPartitionIdentityWitness
