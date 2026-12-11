import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under me/b30-mersenne-composite-m11-factor/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest prime divisor `p ≤ C` of the first composite prime-exponent Mersenne number `2^{11} - 1` (`C = 23` exact). -/
def target_pred (C : ℝ) : Prop :=
  ¬ Nat.Prime (2 ^ 11 - 1) ∧ ∃ p : ℕ, Nat.Prime p ∧ p ∣ (2 ^ 11 - 1) ∧ (p : ℝ) ≤ C

theorem target_bound : target_pred (23) := by
  exact ⟨by norm_num, 23, by norm_num, by decide, le_rfl⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
