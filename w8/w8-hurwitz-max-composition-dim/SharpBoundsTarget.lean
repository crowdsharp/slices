import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Hurwitz Theorem Maximal Normed Division Algebra Dimension Over ℝ (Octonions 𝕆, Exact C = 8) (`w8-hurwitz-max-composition-dim`):
    By Hurwitz's theorem (1898), normed division algebras over ℝ exist only in dimensions 1, 2, 4, and maximal C = 8. -/
def target_pred (C : ℝ) : Prop := (1 : ℝ) ≤ C ∧ C ≤ 8

end SharpBounds

namespace SharpBounds

open scoped Quaternion

/-- The Cayley–Dickson vector space obtained by doubling the quaternions. -/
theorem cayleyDicksonDimension : Module.finrank ℝ (ℍ[ℝ] × ℍ[ℝ]) = 8 := by
  norm_num [Module.finrank_prod, Quaternion.finrank_eq_four]

/-- Degen's eight-square identity for the Cayley–Dickson multiplication. -/
theorem degenEightSquare (a b c d : ℍ[ℝ]) :
    Quaternion.normSq (a*c - star d*b) + Quaternion.normSq (d*a + b*star c) =
      (Quaternion.normSq a + Quaternion.normSq b) * (Quaternion.normSq c + Quaternion.normSq d) := by
  simp only [Quaternion.normSq_def', Quaternion.re_sub, Quaternion.imI_sub,
    Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

theorem target_bound : target_pred (8 : ℝ) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.degenEightSquare
