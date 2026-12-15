import FarkasAlternativeDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace FarkasAlternativeDag.NonzeroVectorPositiveNormSqAdapter

theorem nonzero_pos_norm_sq_ok : Specs.NonzeroVectorPositiveNormSqAdapterSpec := by
  intro m r ⟨i, hi⟩
  exact Finset.sum_pos' (fun j _ => sq_nonneg (r j))
    ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

#print axioms nonzero_pos_norm_sq_ok
end FarkasAlternativeDag.NonzeroVectorPositiveNormSqAdapter
