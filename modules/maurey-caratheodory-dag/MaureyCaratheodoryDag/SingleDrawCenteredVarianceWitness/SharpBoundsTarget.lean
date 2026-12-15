import MaureyCaratheodoryDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace MaureyCaratheodoryDag.SingleDrawCenteredVarianceWitness


theorem single_draw_variance_ok : MaureyCaratheodoryDag.Specs.SingleDrawCenteredVarianceWitnessSpec := by
  classical
  intro m d R v w _ hv hw hmass
  let a (c : Fin d) := ∑ j : Fin m, w j * v j c
  have hcenter (c : Fin d) : (∑ j : Fin m, w j * (v j c - a c)^2) =
      (∑ j : Fin m, w j * (v j c)^2) - (a c)^2 := by
    calc
      _ = ∑ j : Fin m, (w j * (v j c)^2 - (2 * a c) * (w j * v j c) + w j * (a c)^2) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hmass]
        change (∑ j : Fin m, w j * (v j c)^2) - (2 * a c) * a c + 1 * (a c)^2 = _
        ring
  change (∑ j : Fin m, w j * ∑ c : Fin d, (v j c - a c)^2) ≤ _
  calc
    _ = ∑ c : Fin d, ∑ j : Fin m, w j * (v j c - a c)^2 := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ c : Fin d, ∑ j : Fin m, w j * (v j c)^2 := by
      exact Finset.sum_le_sum (fun c _ => (hcenter c).le.trans (sub_le_self _ (sq_nonneg _)))
    _ = ∑ j : Fin m, w j * ∑ c : Fin d, (v j c)^2 := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
    _ ≤ ∑ j : Fin m, w j * R^2 :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hv j) (hw j))
    _ = _ := by rw [← Finset.sum_mul, hmass, one_mul]

end MaureyCaratheodoryDag.SingleDrawCenteredVarianceWitness
