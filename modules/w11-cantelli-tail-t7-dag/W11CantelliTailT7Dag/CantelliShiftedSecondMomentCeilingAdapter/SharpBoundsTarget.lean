import W11CantelliTailT7Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace W11CantelliTailT7Dag.CantelliShiftedSecondMomentCeilingAdapter

open Specs

theorem cantelli_moment_ceil_ok : CantelliShiftedSecondMomentCeilingAdapterSpec := by
  intro n w x hmass hmean hvar
  calc
    (∑ i : Fin n, w i * ((7 : ℝ) * x i + 1) ^ 2) =
        ∑ i : Fin n, ((49 : ℝ) * (w i * x i ^ 2) + (14 : ℝ) * (w i * x i) + w i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (49 : ℝ) * (∑ i : Fin n, w i * x i ^ 2) + 1 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hmass, hmean, mul_zero, add_zero]
    _ ≤ _ := by linarith only [hvar]

#print axioms cantelli_moment_ceil_ok

end W11CantelliTailT7Dag.CantelliShiftedSecondMomentCeilingAdapter
