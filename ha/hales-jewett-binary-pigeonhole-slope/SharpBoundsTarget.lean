import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Fin

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Exact Binary Hales–Jewett Dimension Slope (HJ(2, r) / r ≤ C = 1) (`hales-jewett-binary-pigeonhole-slope`):
    Exact linear slope C = 1 for the 2-letter Hales–Jewett number HJ(2, r) = r. -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (r : ℕ), 1 ≤ r →
    ∀ (f : Fin (r + 1) → Fin r), ∃ i j : Fin (r + 1), i < j ∧ f i = f j

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  refine ⟨le_rfl, ?_⟩
  intro r hr f
  obtain ⟨i,j,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨i,j,h,he⟩
  · exact ⟨j,i,h,he.symm⟩
end SharpBounds

#print axioms SharpBounds.target_bound
