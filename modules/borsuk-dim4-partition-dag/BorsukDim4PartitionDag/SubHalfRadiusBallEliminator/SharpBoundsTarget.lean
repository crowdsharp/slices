import BorsukDim4PartitionDag.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace BorsukDim4PartitionDag.SubHalfRadiusBallEliminator


theorem sub_half_radius_borsuk4_ok : BorsukDim4PartitionDag.Specs.SubHalfRadiusBallEliminatorSpec := by
  intro X x₀ r₀ h0 hr hball
  refine ⟨2 * r₀, fun _ => 0, by linarith, ?_⟩
  intro x hx y hy _
  have hsum :
      (∑ j : Fin 4, (x j - y j) ^ 2) ≤
      (∑ j : Fin 4, (2 * (x j - x₀ j) ^ 2 + 2 * (y j - x₀ j) ^ 2)) := by
    apply Finset.sum_le_sum
    intro j _
    nlinarith only [sq_nonneg ((x j - x₀ j) + (y j - x₀ j))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  nlinarith only [hsum, hball x hx, hball y hy]

end BorsukDim4PartitionDag.SubHalfRadiusBallEliminator
