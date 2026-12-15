import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Waring Minimal Cube Count for n = 39 ≤ C (Exact 6 cubes) (Minimal sum-of-cubes representation length for n = 39). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ L : List ℕ, (L.map (fun x => x ^ 3)).sum = 39 ∧ (L.length : ℝ) ≤ C

theorem target_bound : target_pred (6) := by
  refine ⟨[3, 2, 1, 1, 1, 1], ?_⟩
  norm_num [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
