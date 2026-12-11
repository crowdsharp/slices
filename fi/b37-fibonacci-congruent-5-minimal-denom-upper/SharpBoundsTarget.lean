import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fi/b37-fibonacci-congruent-5-minimal-denom-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimal Common Denominator d ≤ C of a Rational Right Triangle (p/d, q/d, r/d) of Area 5 (`exists p, q, r, d >= 1, p^2 + q^2 = r^2 and p * q = 10 * d^2 and d <= C  (Fibonacci 1225: d = 6 via 9/6, 40/6, 41/6)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ p q r d : ℕ, 1 ≤ d ∧ p ^ 2 + q ^ 2 = r ^ 2 ∧ p * q = 10 * d ^ 2 ∧ (d : ℝ) ≤ C

theorem target_bound : target_pred (6) := by
  exact ⟨9, 40, 41, 6, by norm_num, by norm_num, by norm_num, le_rfl⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
