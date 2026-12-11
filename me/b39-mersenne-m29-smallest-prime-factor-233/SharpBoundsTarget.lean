import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under me/b39-mersenne-m29-smallest-prime-factor-233/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest Prime Divisor q ≤ C of Composite Mersenne Number M₂₉ = 2²⁹ − 1 = 536,870,911 (`min{q prime : q | (2^29 - 1)} <= C  (1103 -> Euler sharp minimum q = 233 = 8*29 + 1)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ q : ℕ, Nat.Prime q ∧ q ∣ (2 ^ 29 - 1) ∧ (q : ℝ) ≤ C

theorem target_bound : target_pred (233) := by
  exact ⟨233, by norm_num, by decide, le_rfl⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
