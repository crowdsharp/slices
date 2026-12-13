import W11CantelliTailT2Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

namespace W11CantelliTailT2Dag.CantelliShiftedSecondMomentCeilingAdapter

theorem cantelli_moment_ceil_ok : W11CantelliTailT2Dag.Specs.CantelliShiftedSecondMomentCeilingAdapterSpec := by
  intro n w x hmass hmean hvar
  calc
    _ = ∑ i : Fin n, ((4 : ℝ) * (w i * (x i)^2) + (4 : ℝ) * (w i * x i) + w i) :=
      Finset.sum_congr rfl fun _ _ => by ring1
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hmass, hmean]
      linarith only [hvar]


end W11CantelliTailT2Dag.CantelliShiftedSecondMomentCeilingAdapter
