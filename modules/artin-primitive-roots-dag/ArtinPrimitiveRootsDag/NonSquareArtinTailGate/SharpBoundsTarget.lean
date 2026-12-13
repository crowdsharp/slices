import ArtinPrimitiveRootsDag.Specs

open scoped Classical

namespace ArtinPrimitiveRootsDag.NonSquareArtinTailGate


theorem non_square_artin_tail_gate_ok : ArtinPrimitiveRootsDag.Specs.NonSquareArtinTailGateSpec := by
  intro _ _ hprefix htail a hneg hsquare N
  change ∃ p : ℕ, N ≤ p ∧ Specs.IsArtinPrimRootMod a p
  by_cases h : a = 2 ∧ N ≤ 37
  · rw [h.1]
    exact hprefix N h.2
  exact htail a hneg hsquare N h

end ArtinPrimitiveRootsDag.NonSquareArtinTailGate
