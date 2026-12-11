/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ze/zeckendorf-even-fib-sum-m5/ (exclude .lake/) -/

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Even-Index Zeckendorf Cap F₂ + F₄ + F₆ + F₈ + F₁₀ = F₁₁ − 1 = 88 (`zeckendorf-even-fib-sum-m5`):
    Exact sum 88 of the first five even-indexed Fibonacci numbers. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ ((∑ i ∈ Finset.Icc 1 5, Nat.fib (2 * i) : ℕ) : ℝ)

theorem target_bound : target_prop (88 : ℝ) := by
  have h : (∑ i ∈ Finset.Icc 1 5, Nat.fib (2 * i) : ℕ) = 88 := by decide +kernel
  norm_num [target_prop,h]

#print axioms target_bound

end SharpBounds
