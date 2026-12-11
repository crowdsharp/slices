import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cu/b41-cunningham-chain-len6-min-end-2879/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest Terminal Prime p₆ ≤ C of a Length-6 Cunningham Chain of the First Kind (p_{i+1} = 2p_i + 1) (`min{32*p1 + 31 : forall j in [0..5], Prime(2^j * (p1 + 1) - 1)} <= C  (5000 -> sharp 2879 from p1 = 89)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ p : ℕ, (∀ j ∈ Finset.Icc 0 5, Nat.Prime (2 ^ j * (p + 1) - 1)) ∧ ((32 * p + 31 : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (2879) := by
  refine ⟨89, ?_, by norm_num⟩
  intro j hj
  obtain ⟨_, hj5⟩ := Finset.mem_Icc.mp hj
  interval_cases j <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
