import ChowlaCorrelationsDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace ChowlaCorrelationsDag.OnePlusEpsilonTrivialChowlaEliminator


theorem one_plus_eps_chowla_ok : ChowlaCorrelationsDag.Specs.OnePlusEpsilonTrivialChowlaEliminatorSpec := by
  intro hUnit k h _ ε hε N
  have habs (n : ℕ) : |∏ j : Fin k, Specs.liouvilleSign (n + h j)| = 1 := by
    rw [Finset.abs_prod]
    simp only [hUnit.1, Finset.prod_const_one]
  calc
    |∑ n ∈ Finset.Icc 1 N, ∏ j : Fin k, Specs.liouvilleSign (n + h j)| ≤
        ∑ n ∈ Finset.Icc 1 N, |∏ j : Fin k, Specs.liouvilleSign (n + h j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = (N : ℝ) := by simp [habs, Nat.card_Icc]
    _ ≤ ε * (N : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hε

end ChowlaCorrelationsDag.OnePlusEpsilonTrivialChowlaEliminator
