import GrahamPollakDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace GrahamPollakDag.PositiveSumSquaresAdapter
open GrahamPollakDag.Specs
theorem positive_sum_squares_ok : PositiveSumSquaresAdapterSpec := by
  rintro n x ⟨u, hu⟩
  exact (sq_pos_of_ne_zero hu).trans_le
    (Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ u))
#print axioms positive_sum_squares_ok
end GrahamPollakDag.PositiveSumSquaresAdapter
