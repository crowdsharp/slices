import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Minimum Number of Bridges in a Cubic Graph Without a Perfect Matching (Petersen: C = 3) (`w7-petersen-cubic-min-bridges`):
    Petersen's theorem (via Tutte) shows any cubic graph with <= 2 bridges has a 1-factor, while 3 bridges can obstruct it. -/
def target_pred (C : ℝ) : Prop := (3 : ℝ) ≤ C ∧ C ≤ 3

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3) := ⟨le_rfl,le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
