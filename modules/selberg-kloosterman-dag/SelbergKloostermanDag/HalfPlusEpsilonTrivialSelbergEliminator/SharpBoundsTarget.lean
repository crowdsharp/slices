import SelbergKloostermanDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SelbergKloostermanDag.HalfPlusEpsilonTrivialSelbergEliminator


theorem half_plus_selberg_kloos_ok : SelbergKloostermanDag.Specs.HalfPlusEpsilonTrivialSelbergEliminatorSpec := by
  intro bound ε hε q a b hq _
  rw [one_mul]
  refine (bound.2 q a b hq).trans ?_
  have hbase : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  nth_rw 1 [← Real.rpow_one (q : ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le hbase (by
    linarith)

end SelbergKloostermanDag.HalfPlusEpsilonTrivialSelbergEliminator
