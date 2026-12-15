import NeymanPearsonUmpDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace NeymanPearsonUmpDag.LagrangianPowerExcessLowerWitness


theorem lagrangian_np_excess_ok : NeymanPearsonUmpDag.Specs.LagrangianPowerExcessLowerWitnessSpec := by
  intro Ω inst p0 p1 φStar φ k hφ hStar hhi hlo
  have hp (x : Ω) : k * (φStar x * p0 x - φ x * p0 x) ≤ φStar x * p1 x - φ x * p1 x := by
    have h : 0 ≤ (φStar x - φ x) * (p1 x - k * p0 x) := by
      rcases lt_trichotomy (p1 x) (k * p0 x) with hlt | heq | hgt
      · rw [hlo x hlt]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hφ x).1) (sub_nonpos.mpr hlt.le)
      · simp [heq]
      · rw [hhi x hgt]
        exact mul_nonneg (sub_nonneg.mpr (hφ x).2) (sub_nonneg.mpr hgt.le)
    nlinarith only [h]
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    using Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hp x)

end NeymanPearsonUmpDag.LagrangianPowerExcessLowerWitness
