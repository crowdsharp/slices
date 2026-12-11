/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/de/b150-dedekind-psi-sum-n55/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Summatory Dedekind Psi Ψ_Ded(55) (N = 55). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ n ∈ Finset.Icc 1 55, (n * ∏ p ∈ n.primeFactors, (p + 1)) / (∏ p ∈ n.primeFactors, p) : ℕ) : ℝ)

set_option maxRecDepth 4096 in
theorem target_bound : target_pred 2318 := by
  unfold target_pred
  have h : (∑ n ∈ Finset.Icc 1 55, (n * ∏ p ∈ n.primeFactors, (p + 1)) /
      (∏ p ∈ n.primeFactors, p) : ℕ) = 2318 := by
    decide +kernel
  rw [h]
  norm_num

#print axioms target_bound

end SharpBounds
