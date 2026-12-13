import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under si/b213-sigma7-n33/ (exclude .lake/) -/


namespace SharpBounds

/-- Divisor Power Sum σ₇(n) at n = 33 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ d ∈ Nat.divisors 33, ((d : ℝ) ^ 7))

theorem target_bound : target_pred (42637932336) := by
  have exactValue : (∑ d ∈ Nat.divisors 33, d ^ 7) = 42637932336 := by
    decide +kernel
  unfold target_pred
  exact_mod_cast exactValue.ge

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
