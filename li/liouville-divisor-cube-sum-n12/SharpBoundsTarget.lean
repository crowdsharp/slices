/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under li/liouville-divisor-cube-sum-n12/ (exclude .lake/) -/

import Mathlib.NumberTheory.Divisors
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Liouville Divisor-Cube Sum at Highly Composite n = 12 (∑_{d ∣ 12} τ(d)³ = 18² = 324) (`liouville-divisor-cube-sum-n12`):
    Exact evaluation 324 of Liouville's divisor-cube sum ∑_{d ∣ 12} τ(d)³. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ ((∑ d ∈ (12 : ℕ).divisors, (d.divisors.card) ^ 3 : ℕ) : ℝ)

theorem target_bound : target_prop (324 : ℝ) := by
  have h : (∑ d ∈ (12 : ℕ).divisors, (d.divisors.card) ^ 3 : ℕ) = 324 := by decide +kernel
  norm_num [target_prop,h]

#print axioms target_bound

end SharpBounds
