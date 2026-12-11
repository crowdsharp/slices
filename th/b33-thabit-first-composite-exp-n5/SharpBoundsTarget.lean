import Mathlib.Tactic.NormNum.Prime
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/th/b33-thabit-first-composite-exp-n5/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest Exponent n ≥ 1 for Which the Thabit Number 3·2^n − 1 Is Composite (`min {n >= 1 : not Prime (3 * 2^n - 1)} = C  (n=1:5, n=2:11, n=3:23, n=4:47, n=5:95=5*19)`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → (n : ℝ) < C → Nat.Prime (3 * 2 ^ n - 1)) ∧ ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ C ∧ ¬ Nat.Prime (3 * 2 ^ n - 1)

theorem target_bound : target_pred (5) := by
  refine ⟨?_, ⟨5, by norm_num⟩⟩
  intro n hn hlt
  have hu : n < 5 := by exact_mod_cast hlt
  interval_cases n <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
