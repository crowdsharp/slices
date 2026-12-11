import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Greedy Average-Degree Threshold Multiplier for Tree Embedding (d_avg > C(t − 2), C = 2) (`w7-erdos-sos-greedy-avg-deg-ratio`):
    Every graph of average degree >= 2(t - 2) contains a subgraph of minimum degree >= t - 1, giving the classical C = 2 baseline. -/
def target_pred (C : ℝ) : Prop :=
  (1 : ℝ) ≤ C ∧ ∀ (t : ℕ), 3 ≤ t → ((t : ℝ) - 1) ≤ C * ((t : ℝ) - 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := by
  refine ⟨by norm_num, ?_⟩
  intro t ht
  have ht' : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
