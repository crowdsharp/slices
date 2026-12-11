import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cu/b32-cunningham-chain-first-kind-len5/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest starting prime `p ≤ C` of a length-5 Cunningham chain `p_{j+1} = 2 p_j + 1` (`C = 2` exact). -/
def target_pred (C : ℝ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ (p : ℝ) ≤ C ∧ ∀ j < 5, Nat.Prime (2 ^ j * (p + 1) - 1)

theorem target_bound : target_pred (2) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  intro j hj
  interval_cases j <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
