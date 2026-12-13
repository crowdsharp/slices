import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under su/b161-summatory-omega-n40/ (exclude .lake/) -/


namespace SharpBounds

/-- Summatory Distinct Prime Divisors ∑_{n≤40} ω(n) (N = 40). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ n ∈ Finset.Icc 1 40, n.primeFactors.card : ℕ) : ℝ)

theorem target_bound : target_pred (60) := by
  unfold target_pred
  have h : (∑ k ∈ Finset.Icc (1 : ℕ) 40, k.primeFactors.card) = 60 := by decide +kernel
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
