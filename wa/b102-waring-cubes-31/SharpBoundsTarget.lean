import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Waring Minimal Cube Count for n = 31 ≤ C (Exact 5 cubes) (Minimal sum-of-cubes representation length for n = 31). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ L : List ℕ, (L.map (fun x => x ^ 3)).sum = 31 ∧ (L.length : ℝ) ≤ C

theorem target_bound : target_pred (5) := by
  refine ⟨[3, 1, 1, 1, 1], ?_⟩
  norm_num [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
