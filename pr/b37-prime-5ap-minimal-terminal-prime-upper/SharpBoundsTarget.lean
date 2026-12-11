import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pr/b37-prime-5ap-minimal-terminal-prime-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimal Terminal Prime a + 4d ≤ C of a 5-Term Arithmetic Progression of Primes (`exists a, d >= 1, (forall j < 5, a + j*d prime) and a + 4*d <= C  (sharp minimum 29 via 5, 11, 17, 23, 29)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ (∀ j ∈ Finset.range 5, Nat.Prime (a + j * d)) ∧ ((a + 4 * d : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (29) := by
  refine ⟨5, 6, by decide, by decide, ?_, le_rfl⟩
  intro j hj
  have h := Finset.mem_range.mp hj
  interval_cases j <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
