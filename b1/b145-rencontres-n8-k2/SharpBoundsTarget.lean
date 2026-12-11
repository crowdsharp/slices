/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/re/b145-rencontres-n8-k2/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Rencontres Number D_{8,2} (2 Fixed Points) (n = 8, k = 2). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose 8 2 : ℤ) * ∑ j ∈ Finset.range (6 + 1), ((-1 : ℤ) ^ j) * ((Nat.factorial 6 / Nat.factorial j : ℕ) : ℤ)) : ℝ)

theorem target_bound : target_pred 7420 := by
  unfold target_pred
  have h : (Nat.choose 8 2 : ℤ) * (∑ j ∈ Finset.range (6 + 1),
      ((-1 : ℤ) ^ j) * ((Nat.factorial 6 / Nat.factorial j : ℕ) : ℤ)) = 7420 := by
    decide +kernel
  exact le_of_eq (by
    simpa only [Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat] using (congrArg (fun z : ℤ => (z : ℝ)) h).symm)

#print axioms target_bound

end SharpBounds
