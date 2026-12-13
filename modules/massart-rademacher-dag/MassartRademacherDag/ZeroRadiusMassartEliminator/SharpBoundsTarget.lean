import MassartRademacherDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace MassartRademacherDag.ZeroRadiusMassartEliminator


theorem zero_radius_massart_ok : MassartRademacherDag.Specs.ZeroRadiusMassartEliminatorSpec := by
  intro N m v choice _ h
  have hv (j : Fin N) (i : Fin m) : v j i = 0 := by
    have hle := Finset.single_le_sum (f := fun t => (v j t) ^ 2)
      (fun t _ => sq_nonneg (v j t)) (Finset.mem_univ i)
    exact mul_self_eq_zero.mp (by simpa only [pow_two] using le_antisymm (hle.trans (h j)) (sq_nonneg _))
  simp [hv]

end MassartRademacherDag.ZeroRadiusMassartEliminator
