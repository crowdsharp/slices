/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ja/b141-jacobi-r2-n125/ (exclude .lake/) -/

import Mathlib.NumberTheory.Divisors
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Two-Square Representation Count r₂(125) (n = 125). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((4 : ℤ) * ((Finset.filter (fun d => d % 4 = 1) (Nat.divisors 125)).card : ℤ) - (4 : ℤ) * ((Finset.filter (fun d => d % 4 = 3) (Nat.divisors 125)).card : ℤ) : ℝ)

set_option maxRecDepth 4096 in
theorem target_bound : target_pred 16 := by
  unfold target_pred
  have h : (4 : ℤ) * ((Finset.filter (fun d => d % 4 = 1) (Nat.divisors 125)).card : ℤ) -
      (4 : ℤ) * ((Finset.filter (fun d => d % 4 = 3) (Nat.divisors 125)).card : ℤ) = 16 := by
    decide +kernel
  exact le_of_eq (by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
      using (congrArg (fun z : ℤ => (z : ℝ)) h).symm)

#print axioms target_bound

end SharpBounds
