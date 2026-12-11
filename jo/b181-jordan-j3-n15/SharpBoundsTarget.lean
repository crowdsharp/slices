/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/jo/b181-jordan-j3-n15/ (exclude .lake/) -/

import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Jordan Third Totient J₃(15) (n = 15). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ d ∈ Nat.divisors 15, (ArithmeticFunction.moebius d : ℤ) * ((15 / d : ℕ) : ℤ) ^ 3) : ℝ)

theorem target_bound : target_pred 3224 := by
  unfold target_pred
  have h : (∑ d ∈ Nat.divisors 15, (ArithmeticFunction.moebius d : ℤ) *
      ((15 / d : ℕ) : ℤ) ^ 3) = 3224 := by decide +kernel
  simp only [← Int.cast_pow, ← Int.cast_mul, ← Int.cast_sum, h]
  norm_num

#print axioms target_bound

end SharpBounds
