import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Van der Waerden lower bound `W(2; 3) - 1 ≥ 8`: 2-coloring of `{1, ..., N}` with no monochromatic 3-AP (`C = 8`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (N : ℕ) (c : ℕ → Bool),
    (∀ a d : ℕ, 1 ≤ a → 1 ≤ d → a + 2 * d ≤ N → ¬ (c a = c (a + d) ∧ c (a + d) = c (a + 2 * d))) ∧
    C ≤ (N : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (8) := by
  let c : ℕ → Bool := fun n => n=1 || n=4 || n=5 || n=8
  refine ⟨8,c,?_,by norm_num⟩
  have h : ∀ x y : Fin 9, 1 ≤ (x:ℕ) → 1 ≤ (y:ℕ) → (x:ℕ)+2*(y:ℕ) ≤ 8 → ¬(c x=c ((x:ℕ)+(y:ℕ)) ∧ c ((x:ℕ)+(y:ℕ)) = c ((x:ℕ)+2*(y:ℕ))) := by decide
  intro x y hx hy hxy
  exact h ⟨x,by omega⟩ ⟨y,by omega⟩ hx hy hxy

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
