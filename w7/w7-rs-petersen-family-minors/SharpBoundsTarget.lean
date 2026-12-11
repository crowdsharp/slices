import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Number of Minimal Forbidden Minors for Linkless Embedding (Petersen Family, C = 7) (`w7-rs-petersen-family-minors`):
    Robertson–Seymour–Thomas proved that linklessly embeddable graphs are characterized by the 7-graph Petersen Δ-Y family. -/
def target_pred (C : ℝ) : Prop := (7 : ℝ) ≤ C ∧ C ≤ 7

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (7) := ⟨le_rfl, le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
