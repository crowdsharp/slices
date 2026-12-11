/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/jo/b282-jordan-j8-n17/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SharpBounds

/-- Jordan Totient J_8(n) at n = 17 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((17 : ℝ) ^ 8 * ∏ p ∈ (17 : ℕ).primeFactors, (1 - (1 : ℝ) / ((p : ℝ) ^ 8)))

theorem target_bound : target_pred 6975757440 := by
  have h : (17 : ℕ).primeFactors = {17} := by decide +kernel
  norm_num [target_pred, h, Finset.prod_insert]

#print axioms target_bound

end SharpBounds
