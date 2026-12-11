/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fa/farey-sequence-f5-exact-length/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Term Count of the Order-5 Farey Sequence |ℱ₅| = 1 + ∑_{k=1}⁵ φ(k) = 11 (`farey-sequence-f5-exact-length`):
    Exact cardinality 11 of the order-5 Farey sequence ℱ₅. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ ((1 + ∑ k ∈ Finset.Icc 1 5, Nat.totient k : ℕ) : ℝ)

theorem target_bound : target_prop (11 : ℝ) := by
  have h : (1 + ∑ k ∈ Finset.Icc 1 5, Nat.totient k : ℕ) = 11 := by decide +kernel
  norm_num [target_prop,h]

#print axioms target_bound

end SharpBounds
