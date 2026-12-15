import KobonTenLinesDag.Specs

open scoped Classical

namespace KobonTenLinesDag.ThreeLinesAtMostOneBoundedTriangleWitness


theorem three_lines_one_tri_kobon_ok : KobonTenLinesDag.Specs.ThreeLinesAtMostOneBoundedTriangleWitnessSpec := by
  classical
  intro a b c t₁ t₂ p₁ p₂ _ _ _
  by_cases h : ∀ u : Fin 3,
    (0 < a (t₁ u) * p₁ 0 + b (t₁ u) * p₁ 1 + c (t₁ u)) =
    (0 < a (t₁ u) * p₂ 0 + b (t₁ u) * p₂ 1 + c (t₁ u))
  · exact Or.inl h
  · exact Or.inr (not_forall.mp h)

end KobonTenLinesDag.ThreeLinesAtMostOneBoundedTriangleWitness
