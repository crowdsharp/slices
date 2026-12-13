import W11CantelliTailT6Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace W11CantelliTailT6Dag.CantelliShiftedSecondMomentCeilingAdapter

open Specs

theorem cantelli_moment_ceil_ok : CantelliShiftedSecondMomentCeilingAdapterSpec := by
  intro n w x hmass hmean hvar
  calc
    (∑ i : Fin n, w i * ((6 : ℝ) * x i + 1) ^ 2) =
        ∑ i : Fin n, ((36 : ℝ) * (w i * x i ^ 2) + (12 : ℝ) * (w i * x i) + w i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (36 : ℝ) * (∑ i : Fin n, w i * x i ^ 2) + 1 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hmass, hmean, mul_zero, add_zero]
    _ ≤ _ := by linarith only [hvar]

#print axioms cantelli_moment_ceil_ok

end W11CantelliTailT6Dag.CantelliShiftedSecondMomentCeilingAdapter
