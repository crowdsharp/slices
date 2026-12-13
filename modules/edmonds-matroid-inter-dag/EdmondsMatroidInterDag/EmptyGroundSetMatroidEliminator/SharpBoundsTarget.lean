import EdmondsMatroidInterDag.Specs

open scoped Classical

namespace EdmondsMatroidInterDag.EmptyGroundSetMatroidEliminator


theorem empty_matroid_inter_ok : EdmondsMatroidInterDag.Specs.EmptyGroundSetMatroidEliminatorSpec := by
  intro r₁ r₂ h₁ h₂
  exact ⟨∅, ∅, by simp [h₁,h₂]⟩

end EdmondsMatroidInterDag.EmptyGroundSetMatroidEliminator
