import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under de/b279-dedekind-psi5-n29/ (exclude .lake/) -/


namespace SharpBounds

/-- Generalized Dedekind ψ_5(n) at n = 29 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((29 : ℝ) ^ 5 * ∏ p ∈ (29 : ℕ).primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ 5)))

theorem target_bound : target_pred (20511150) := by
  unfold target_pred
  have h : (29 : ℕ).primeFactors = {29} := by decide +kernel
  rw [h]
  norm_num [Finset.prod_insert, Finset.prod_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
