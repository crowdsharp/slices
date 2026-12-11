/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/su/b161-summatory-omega-n10/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Summatory Distinct Prime Divisors ∑_{n≤10} ω(n) (N = 10). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ n ∈ Finset.Icc 1 10, n.primeFactors.card : ℕ) : ℝ)

set_option maxRecDepth 4096 in
theorem target_bound : target_pred 11 := by
  unfold target_pred
  have h0 : (∑ k ∈ Finset.Icc 1 10, k.primeFactors.card) = 11 := by
    decide +kernel
  rw [h0] <;> norm_num

#print axioms target_bound

end SharpBounds
