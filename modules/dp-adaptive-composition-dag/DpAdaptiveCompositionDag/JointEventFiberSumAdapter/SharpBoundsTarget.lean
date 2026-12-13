import DpAdaptiveCompositionDag.Specs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace DpAdaptiveCompositionDag.JointEventFiberSumAdapter


theorem joint_event_fiber_sum_ok : DpAdaptiveCompositionDag.Specs.JointEventFiberSumAdapterSpec := by
  classical
  intro Y₁ Y₂ A B E
  calc
    (∑ p ∈ E, A p.1 * B p.1 p.2) =
        ∑ p : Fin Y₁ × Fin Y₂, if p ∈ E then A p.1 * B p.1 p.2 else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext p
      simp
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]

end DpAdaptiveCompositionDag.JointEventFiberSumAdapter
