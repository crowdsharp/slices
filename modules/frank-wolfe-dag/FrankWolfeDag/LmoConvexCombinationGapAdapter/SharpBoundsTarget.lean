import FrankWolfeDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace FrankWolfeDag.LmoConvexCombinationGapAdapter


theorem lmo_convex_gap_ok : FrankWolfeDag.Specs.LmoConvexCombinationGapAdapterSpec := by
  intro d m atoms f g xt st w convex lmo hw hmass
  let gap (a : Fin d → ℝ) := ∑ i : Fin d, g xt i * (a i - xt i)
  let z (i : Fin d) := ∑ j : Fin m, w j * atoms j i
  have weighted : gap st ≤ ∑ j : Fin m, w j * gap (atoms j) := by
    calc
      _ = ∑ j : Fin m, w j * gap st := by rw [← Finset.sum_mul, hmass, one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (lmo j) (hw j))
  have hz : (∑ j : Fin m, w j * gap (atoms j)) = gap z := by
    simp only [gap, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = ∑ j : Fin m, g xt i * (w j * atoms j i - w j * xt i) :=
        Finset.sum_congr rfl (fun j _ => by ring)
      _ = g xt i * (z i - xt i) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul]
  rw [hz] at weighted
  have hg : f xt + gap z ≤ f z := convex xt z
  exact weighted.trans (by linarith only [hg])

end FrankWolfeDag.LmoConvexCombinationGapAdapter
