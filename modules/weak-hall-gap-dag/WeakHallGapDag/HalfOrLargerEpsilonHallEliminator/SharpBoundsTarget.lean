import WeakHallGapDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace WeakHallGapDag.HalfOrLargerEpsilonHallEliminator


theorem eps_ge_half_hall_ok : WeakHallGapDag.Specs.HalfOrLargerEpsilonHallEliminatorSpec := by
  intro ε hε
  refine ⟨1, by norm_num, ?_⟩
  intro x y hx hneq
  rw [one_mul]
  have hbase : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hr : (x : ℝ) ^ ((1 / 2 : ℝ) - ε) ≤ 1 := by
    have h := Real.rpow_le_rpow_of_exponent_le hbase (show (1 / 2 : ℝ) - ε ≤ 0 by linarith)
    simpa using h
  have hInt : (x : ℤ)^3 ≠ (y : ℤ)^2 := by exact_mod_cast hneq
  have hpos : 1 ≤ Int.natAbs ((x : ℤ)^3-(y : ℤ)^2) :=
    Nat.pos_of_ne_zero (fun h => hInt (sub_eq_zero.mp (Int.natAbs_eq_zero.mp h)))
  exact hr.trans (by exact_mod_cast hpos)

end WeakHallGapDag.HalfOrLargerEpsilonHallEliminator
