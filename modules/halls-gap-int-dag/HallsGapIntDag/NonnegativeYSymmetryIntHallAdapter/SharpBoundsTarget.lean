import HallsGapIntDag.Specs
import Mathlib.Tactic.Ring

namespace HallsGapIntDag.NonnegativeYSymmetryIntHallAdapter

open Specs

theorem nonneg_y_symm_int_hall_ok : NonnegativeYSymmetryIntHallAdapterSpec := by
  intro h eps heps
  obtain ⟨c, hc, hb⟩ := h eps heps
  refine ⟨c, hc, fun x y hx hne => ?_⟩
  by_cases hy : 0 ≤ y
  · exact hb x y hx hy hne
  have hid : (-y) ^ 2 = y ^ 2 := by ring
  have hh := hb x (-y) hx (by omega) (by rwa [hid])
  simpa only [Int.cast_neg, even_two.neg_pow] using hh

#print axioms nonneg_y_symm_int_hall_ok

end HallsGapIntDag.NonnegativeYSymmetryIntHallAdapter
