import ChristofidesTspMatchingDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace ChristofidesTspMatchingDag.MinOfTwoHalfSumAdapter


theorem min_of_two_half_ok : ChristofidesTspMatchingDag.Specs.MinOfTwoHalfSumAdapterSpec := by
  intro A B T hsum
  by_cases h : A ≤ (1 / 2 : ℝ) * T
  · exact Or.inl h
  · exact Or.inr (by linarith only [hsum, lt_of_not_ge h])

end ChristofidesTspMatchingDag.MinOfTwoHalfSumAdapter
