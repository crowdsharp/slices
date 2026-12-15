import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under si/b215-sigma9-n51/ (exclude .lake/) -/


namespace SharpBounds

/-- Divisor Power Sum σ₉(n) at n = 51 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ d ∈ Nat.divisors 51, ((d : ℝ) ^ 9))

theorem target_bound : target_pred (2334283760986632) := by
  unfold target_pred
  have h : (∑ d ∈ Nat.divisors 51, d^9) = 2334283760986632 := by
    decide +kernel
  have hr : (∑ d ∈ Nat.divisors 51, (d : ℝ)^9) = (2334283760986632 : ℝ) := by
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using congrArg (fun x : ℕ => (x : ℝ)) h
  rw [hr]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
