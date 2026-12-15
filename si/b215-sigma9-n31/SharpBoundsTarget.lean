import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under si/b215-sigma9-n31/ (exclude .lake/) -/


namespace SharpBounds

/-- Divisor Power Sum σ₉(n) at n = 31 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ d ∈ Nat.divisors 31, ((d : ℝ) ^ 9))

theorem target_bound : target_pred (26439622160672) := by
  have exactValue : (∑ d ∈ Nat.divisors 31, d ^ 9) = 26439622160672 := by
    decide +kernel
  unfold target_pred
  exact_mod_cast exactValue.ge

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
