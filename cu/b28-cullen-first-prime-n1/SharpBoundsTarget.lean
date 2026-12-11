import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cu/b28-cullen-first-prime-n1/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest positive index `n ≤ C` yielding a Cullen prime `C_n = n · 2^n + 1` (`C = 1` exact, `C₁ = 3`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ C ∧ Nat.Prime (n * 2 ^ n + 1)

theorem target_bound : target_pred (1) := by
  exact ⟨1, le_rfl, le_rfl, Nat.prime_three⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
