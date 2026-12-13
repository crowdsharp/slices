import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under be/b406-beta4-alt-n33/ (exclude .lake/) -/


namespace SharpBounds

/-- Dirichlet Beta β(4) Partial Sums (n = 33) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range 33, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 4))

theorem target_bound : target_pred (115163314988705727507276211835168286401472044510561912180950730409324988478586306667509476959307238401/116450726913249140967725114177236418290515124494330826794525124668004836835354920113812901460312890625) := by
  norm_num [target_pred, Finset.sum_range_succ]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
