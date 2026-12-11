/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w6/w6-nicomachus-quartic-coeff/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Sharp Quartic Leading Coefficient of ∑_{k=1}^n k³ (∑ k³ ≥ C · n⁴, Exact C = 1/4) (`w6-nicomachus-quartic-coeff`):
    Exact sharp lower leading coefficient 1/4 of ∑_{k=1}^n k³ = n²(n+1)²/4 ≥ n⁴/4. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 1 ≤ n → C * ((n : ℝ) ^ 4) ≤ (∑ k ∈ Finset.range (n + 1), ((k : ℝ) ^ 3))

private theorem nicomachus (n : ℕ) :
    4 * (∑ k ∈ Finset.range (n+1), k^3) = n^2*(n+1)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

theorem target_bound : target_pred (1/4) := by
  refine ⟨by norm_num, fun n _ => ?_⟩
  have h : (4:ℝ) * (∑ k ∈ Finset.range (n+1), ((k:ℝ)^3)) =
      (n:ℝ)^2*((n:ℝ)+1)^2 := by exact_mod_cast nicomachus n
  nlinarith only [h, pow_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) 3,
    sq_nonneg (n:ℝ)]

end SharpBounds

#print axioms SharpBounds.target_bound
