import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pr/b40-primes-6ap-smallest-end-term-157/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest Terminal Prime p + 5d ≤ C of a 6-Term Arithmetic Progression of Primes (`min{p + 5*d : d >= 1, forall j in [0..5], Prime(p + j*d)} <= C  (250 -> sharp 157 via {7,37,67,97,127,157})`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ p d : ℕ, 1 ≤ d ∧ (∀ j ∈ Finset.Icc 0 5, Nat.Prime (p + j * d)) ∧ ((p + 5 * d : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (157) := by
  refine ⟨7, 30, by decide, ?_, le_rfl⟩
  intro j hj
  have h := (Finset.mem_Icc.mp hj).2
  interval_cases j <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
