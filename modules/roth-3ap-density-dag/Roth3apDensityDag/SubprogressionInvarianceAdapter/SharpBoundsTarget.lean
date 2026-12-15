import Roth3apDensityDag.Specs
import Mathlib.Tactic.Ring

namespace Roth3apDensityDag.SubprogressionInvarianceAdapter

theorem subprogression_invariance_ok : Specs.SubprogressionInvarianceAdapterSpec := by
  intro A a d M hd hfree x hx y hy z hz hxyz
  have h := hfree _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2 _
    (Finset.mem_filter.mp hz).2 (by
      calc
        (a + x*d) + (a + z*d) = 2*a + (x+z)*d := by ring
        _ = 2*(a+y*d) := by rw [hxyz]; ring)
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (Nat.add_left_cancel h)

#print axioms subprogression_invariance_ok

end Roth3apDensityDag.SubprogressionInvarianceAdapter
