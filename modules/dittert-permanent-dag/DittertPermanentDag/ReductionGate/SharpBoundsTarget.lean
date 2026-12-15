import DittertPermanentDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace DittertPermanentDag.ReductionGate
open DittertPermanentDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro amgm boundary interior n hn A hA hsum
  by_cases h : (∃ i : Fin n, (∑ j : Fin n, A i j) = 0) ∨ ∃ j : Fin n, (∑ i : Fin n, A i j) = 0
  · exact boundary amgm n hn A hA hsum h
  · exact interior n hn A hA hsum
      (fun i => lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hA i j) (fun e => h (Or.inl ⟨i, e.symm⟩)))
      (fun j => lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hA i j) (fun e => h (Or.inr ⟨j, e.symm⟩)))
#print axioms reduction_gate_ok
end DittertPermanentDag.ReductionGate
