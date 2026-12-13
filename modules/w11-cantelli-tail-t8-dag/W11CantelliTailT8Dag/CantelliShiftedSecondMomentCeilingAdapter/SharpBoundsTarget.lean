import W11CantelliTailT8Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace W11CantelliTailT8Dag.CantelliShiftedSecondMomentCeilingAdapter

open Specs

theorem cantelli_moment_ceil_ok : CantelliShiftedSecondMomentCeilingAdapterSpec := by
  intro n w x hmass hmean hvar
  calc
    (∑ i : Fin n, w i * ((8 : ℝ) * x i + 1) ^ 2) =
        ∑ i : Fin n, ((64 : ℝ) * (w i * x i ^ 2) + (16 : ℝ) * (w i * x i) + w i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (64 : ℝ) * (∑ i : Fin n, w i * x i ^ 2) + 1 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hmass, hmean, mul_zero, add_zero]
    _ ≤ _ := by linarith only [hvar]

#print axioms cantelli_moment_ceil_ok

end W11CantelliTailT8Dag.CantelliShiftedSecondMomentCeilingAdapter
