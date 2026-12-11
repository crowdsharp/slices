import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Card

namespace SharpBounds

/-- Certified count `≥ C` of positive integer pairs `(x, y)` solving `|2^x - 3^y| = 7` (`C = 2` exact). -/
def target_pred (C : ℝ) : Prop :=
  ∃ S : Finset (ℕ × ℕ), C ≤ (S.card : ℝ) ∧
    ∀ u ∈ S, 1 ≤ u.1 ∧ 1 ≤ u.2 ∧ (2 ^ u.1 + 7 = 3 ^ u.2 ∨ 3 ^ u.2 + 7 = 2 ^ u.1)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := by
  let S : Finset (ℕ × ℕ) := {(1,2),(4,2)}
  have hc : S.card=2 := by decide
  refine ⟨S,by rw [hc]; norm_num,?_⟩
  intro p hp
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
