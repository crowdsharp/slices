import MertensFunctionDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith.Frontend

open scoped Classical

namespace MertensFunctionDag.HalfPlusEpsilonUnconditionalEliminator


theorem half_plus_eps_mertens_ok : MertensFunctionDag.Specs.HalfPlusEpsilonUnconditionalEliminatorSpec := by

  intro ε hε N hN
  let S := (Finset.Icc 1 N).filter Squarefree
  have hCard : S.card ≤ N := by
    have hSub : S ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
    simpa using Finset.card_le_card hSub
  have hBound : |Specs.mertensSum N| ≤ (N : ℝ) := by
    calc
      _ ≤ ∑ j ∈ S, |(-1 : ℝ) ^ j.primeFactors.card| := Finset.abs_sum_le_sum_abs _ _
      _ = (S.card : ℝ) := by simp [abs_pow]
      _ ≤ _ := by exact_mod_cast hCard
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  calc
    _ ≤ (N : ℝ) := hBound
    _ = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (1 : ℝ) * ((N : ℝ) ^ ((1 / 2 : ℝ) + ε)) := by
      rw [one_mul]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)


end MertensFunctionDag.HalfPlusEpsilonUnconditionalEliminator
