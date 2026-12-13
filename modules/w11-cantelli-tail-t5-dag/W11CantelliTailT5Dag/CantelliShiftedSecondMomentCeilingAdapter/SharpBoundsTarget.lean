import W11CantelliTailT5Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

namespace W11CantelliTailT5Dag.CantelliShiftedSecondMomentCeilingAdapter

theorem cantelli_moment_ceil_ok : W11CantelliTailT5Dag.Specs.CantelliShiftedSecondMomentCeilingAdapterSpec := by
  intro n w x hmass hmean hvar
  calc
    _ = ∑ i : Fin n, ((25 : ℝ) * (w i * (x i)^2) + (10 : ℝ) * (w i * x i) + w i) :=
      Finset.sum_congr rfl fun _ _ => by ring1
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hmass, hmean]
      linarith only [hvar]


end W11CantelliTailT5Dag.CantelliShiftedSecondMomentCeilingAdapter
