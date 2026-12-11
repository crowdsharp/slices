import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under me/b43-mersenne-m11-least-factor-23/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest Prime Divisor q ≤ C of the First Composite Prime-Exponent Mersenne Number M₁₁ = 2¹¹ − 1 (`min{q prime : q | (2^11 - 1)} <= C  (89 -> sharp 23 = 2*11 + 1, Regius 1536)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ q : ℕ, Nat.Prime q ∧ q ∣ (2 ^ 11 - 1) ∧ (q : ℝ) ≤ C

theorem target_bound : target_pred (23) := by
  exact ⟨23, by norm_num, by decide, le_rfl⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
