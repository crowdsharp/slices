import SteinOddEgyptianDag.Specs

open scoped Classical

namespace SteinOddEgyptianDag.OddUnitFractionOneStepEliminator


theorem odd_unit_one_step_ok : SteinOddEgyptianDag.Specs.OddUnitFractionOneStepEliminatorSpec := by
  intro b hb hodd
  have hpos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
  refine Specs.OddGreedyTerminates.step _ 1 b (div_pos one_pos hpos)
    (by omega) hodd le_rfl ?_ ?_
  · intro d hd hdb _
    have hdpos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
    exact div_lt_div_of_pos_left one_pos hdpos (by exact_mod_cast hdb)
  · rw [sub_self]
    exact Specs.OddGreedyTerminates.done b

end SteinOddEgyptianDag.OddUnitFractionOneStepEliminator
