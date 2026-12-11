import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Card

namespace SharpBounds

/-- Certified count `≥ C` of positive integer pairs `(x, y)` solving `|2^x - 3^y| = 5` (`C = 3` exact). -/
def target_pred (C : ℝ) : Prop :=
  ∃ S : Finset (ℕ × ℕ), C ≤ (S.card : ℝ) ∧
    ∀ u ∈ S, 1 ≤ u.1 ∧ 1 ≤ u.2 ∧ (2 ^ u.1 + 5 = 3 ^ u.2 ∨ 3 ^ u.2 + 5 = 2 ^ u.1)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3) := by
  let S : Finset (ℕ × ℕ) := {(2,2),(3,1),(5,3)}
  have hc : S.card=3 := by decide
  refine ⟨S,by rw [hc]; norm_num,?_⟩
  intro p hp
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
