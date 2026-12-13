import SteinOddEgyptianDag.Specs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SteinOddEgyptianDag.ThreeFifthsAndFourSeventhsWitness

private theorem nextOdd (r : ℚ) (last d : ℕ) (hr : 0 < r) (hld : last < d)
    (hodd : d % 2 = 1) (hle : 1 / (d : ℚ) ≤ r)
    (hprev : r < 1 / ((d - 2 : ℕ) : ℚ))
    (ht : Specs.OddGreedyTerminates (r - 1 / (d : ℚ)) d) :
    Specs.OddGreedyTerminates r last := by
  refine Specs.OddGreedyTerminates.step r last d hr hld hodd hle ?_ ht
  intro e he hed heodd
  have hpos : (0 : ℚ) < (e : ℚ) := by exact_mod_cast (show 0 < e by omega)
  have hgap : e ≤ d - 2 := by omega
  exact hprev.trans_le (one_div_le_one_div_of_le hpos (by exact_mod_cast hgap))
theorem three_fifths_four_sevenths_ok : SteinOddEgyptianDag.Specs.ThreeFifthsAndFourSeventhsWitnessSpec := by
  constructor
  · apply nextOdd (d := 3) <;> norm_num
    apply nextOdd (d := 5) <;> norm_num
    apply nextOdd (d := 15) <;> norm_num
    exact Specs.OddGreedyTerminates.done 15
  · apply nextOdd (d := 3) <;> norm_num
    apply nextOdd (d := 5) <;> norm_num
    apply nextOdd (d := 27) <;> norm_num
    apply nextOdd (d := 945) <;> norm_num
    exact Specs.OddGreedyTerminates.done 945

end SteinOddEgyptianDag.ThreeFifthsAndFourSeventhsWitness
