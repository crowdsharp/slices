import HallsGapIntDag.Specs

namespace HallsGapIntDag.HalfOrLargerEpsilonIntHallEliminator

open Specs

theorem eps_ge_half_int_hall_ok : HalfOrLargerEpsilonIntHallEliminatorSpec := by
  intro eps heps
  refine ⟨1, zero_lt_one, fun x y hx hxy => ?_⟩
  rw [one_mul]
  apply (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hx) (sub_nonpos.mpr heps)).trans
  have hgap : (1 : ℤ) ≤ |x ^ 3 - y ^ 2| :=
    Int.add_one_le_of_lt (abs_pos.mpr (sub_ne_zero.mpr hxy))
  exact_mod_cast hgap

#print axioms eps_ge_half_int_hall_ok

end HallsGapIntDag.HalfOrLargerEpsilonIntHallEliminator
