import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pr/b32-primorial-prime-p-minus-1-witness/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Largest Lean-certified `n ≥ C` for which `(∏_{p ≤ n} p) - 1` is prime (`n = 13` gives `30029`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ C ≤ (n : ℝ) ∧ Nat.Prime ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p) - 1)

private theorem prime30029 : Nat.Prime 30029 := by norm_num

theorem target_bound : target_pred (16) := by
  refine ⟨16, by decide, by norm_num, ?_⟩
  have hp : (∏ p ∈ (Finset.Icc 1 16).filter Nat.Prime, p) = 30030 := by decide
  rw [hp]
  exact prime30029

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
