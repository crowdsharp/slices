import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Schur number `S(2) ≥ 4`: existence of a sum-free 2-coloring of `{1, ..., N}` (`C = 4`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (N : ℕ) (c : ℕ → Bool),
    (∀ x y : ℕ, 1 ≤ x → 1 ≤ y → x + y ≤ N → ¬ (c x = c y ∧ c y = c (x + y))) ∧
    C ≤ (N : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (4) := by
  let c : ℕ → Bool := fun n => n = 1 || n = 4
  refine ⟨4,c,?_,by norm_num⟩
  have h : ∀ x y : Fin 5, 1 ≤ (x:ℕ) → 1 ≤ (y:ℕ) → (x:ℕ)+(y:ℕ) ≤ 4 → ¬(c x=c y ∧ c y=c ((x:ℕ)+(y:ℕ))) := by decide
  intro x y hx hy hxy
  exact h ⟨x,by omega⟩ ⟨y,by omega⟩ hx hy hxy

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
