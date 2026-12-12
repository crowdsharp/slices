import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Schur number `S(3) ≥ 13`: existence of a sum-free 3-coloring of `{1, ..., N}` (`C = 13`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (N : ℕ) (c : ℕ → Fin 3),
    (∀ x y : ℕ, 1 ≤ x → 1 ≤ y → x + y ≤ N → ¬ (c x = c y ∧ c y = c (x + y))) ∧
    C ≤ (N : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (13) := by
  let c : ℕ → Fin 3 := fun n => if n=1 ∨ n=4 ∨ n=10 ∨ n=13 then 0 else if n=2 ∨ n=3 ∨ n=11 ∨ n=12 then 1 else 2
  refine ⟨13,c,?_,by norm_num⟩
  have h : ∀ x y : Fin 14, 1 ≤ (x:ℕ) → 1 ≤ (y:ℕ) → (x:ℕ)+(y:ℕ) ≤ 13 → ¬(c x=c y ∧ c y=c ((x:ℕ)+(y:ℕ))) := by decide
  intro x y hx hy hxy
  exact h ⟨x,by omega⟩ ⟨y,by omega⟩ hx hy hxy

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
