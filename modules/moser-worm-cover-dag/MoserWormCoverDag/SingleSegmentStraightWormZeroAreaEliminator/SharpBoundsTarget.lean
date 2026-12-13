import MoserWormCoverDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

open scoped Classical

namespace MoserWormCoverDag.SingleSegmentStraightWormZeroAreaEliminator


theorem m1_straight_worm_zero_area_ok : MoserWormCoverDag.Specs.SingleSegmentStraightWormZeroAreaEliminatorSpec := by
  let K : Set (Fin 2 → ℝ) := {p | p 1 = 0}
  have hconv : Convex ℝ K := by
    intro x hx y hy a b _ _ _
    change x 1 = 0 at hx
    change y 1 = 0 at hy
    change (a • x + b • y) 1 = 0
    simp [hx, hy]
  have hKvol : MeasureTheory.volume K = 0 := by
    let t (i : Fin 2) : Set ℝ := if i = 1 then {0} else Set.univ
    have he : K = Set.pi Set.univ t := by
      ext p
      simp [K, t, Set.mem_pi]
    rw [he, MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
    simp [t, show (0 : Fin 2) ≠ 1 by decide]
  refine ⟨K, hconv, by simp [hKvol], by simp [hKvol], ?_⟩
  intro m w hm _
  interval_cases m
  · refine ⟨0, 0, -(w 0 1), fun k => ?_⟩
    have hk : k = 0 := Fin.ext (by have := k.isLt; simp at *)
    simp [K, hk, Specs.RigidPlacement, show (1 : Fin 2) ≠ 0 by decide]
  · let z : ℂ := ⟨w 1 0 - w 0 0, w 1 1 - w 0 1⟩
    have hrotate (θ : ℝ)
        (h : Real.sin θ * (w 1 0 - w 0 0) + Real.cos θ * (w 1 1 - w 0 1) = 0) :
        ∃ θ tx ty : ℝ, ∀ k : Fin 2, Specs.RigidPlacement θ tx ty (w k) ∈ K := by
      refine ⟨θ, 0, -(Real.sin θ * w 0 0 + Real.cos θ * w 0 1), ?_⟩
      have hneq : (1 : Fin 2) ≠ 0 := by decide
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · simp [K, Specs.RigidPlacement, hneq]
      · simp only [K, Set.mem_ofPred_eq, Specs.RigidPlacement, hneq, ite_false]
        linarith only [h]
    by_cases hz : z = 0
    · have hi : w 1 1 - w 0 1 = 0 := congrArg Complex.im hz
      apply hrotate 0
      simp [hi]
    · apply hrotate (-Complex.arg z)
      simp only [Real.sin_neg, Real.cos_neg, Complex.sin_arg, Complex.cos_arg hz]
      change -(z.im / ‖z‖) * z.re + (z.re / ‖z‖) * z.im = 0
      ring

end MoserWormCoverDag.SingleSegmentStraightWormZeroAreaEliminator
