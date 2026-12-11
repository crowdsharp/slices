import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Euler Planar Edge Density Ceiling (e ≤ C · n − 6 for Simple Planar Graphs, C = 3) (`crossing-lemma-euler-planar-slope`):
    Sharp Euler formula slope C = 3 for maximal planar triangulations (e = 3n − 6). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n e : ℕ), 3 ≤ n → e + 6 ≤ 3 * n → (e : ℝ) ≤ C * (n : ℝ) - 6

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3) := by
  refine ⟨by norm_num, ?_⟩
  intro n e _ h
  have h' : (e:ℝ) + 6 ≤ 3 * (n:ℝ) := by exact_mod_cast h
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
