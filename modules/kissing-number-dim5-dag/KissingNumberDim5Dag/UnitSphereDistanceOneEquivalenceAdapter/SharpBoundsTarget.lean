import KissingNumberDim5Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KissingNumberDim5Dag.UnitSphereDistanceOneEquivalenceAdapter

theorem unit_sphere_dist_one_5d_ok : Specs.UnitSphereDistanceOneEquivalenceAdapterSpec := by
  intro x y hx hy
  have hexpand (i : Fin 5) :
      (x i - y i) ^ 2 = (x i ^ 2 + y i ^ 2) - 2 * (x i * y i) := by ring
  rw [Finset.sum_congr rfl (fun i _ => hexpand i), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx, hy]
  constructor <;> intro h <;> linarith only [h]

#print axioms unit_sphere_dist_one_5d_ok
end KissingNumberDim5Dag.UnitSphereDistanceOneEquivalenceAdapter
