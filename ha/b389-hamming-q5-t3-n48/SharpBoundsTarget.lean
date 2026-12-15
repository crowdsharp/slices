import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ha/b389-hamming-q5-t3-n48/ (exclude .lake/) -/


namespace SharpBounds

/-- 5-ary Radius-3 Hamming Ball V_5(48, 3) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (1 + (4 : ℝ) * (48 : ℝ) + ((4 : ℝ) ^ 2) * ((Nat.choose 48 2) : ℝ) + ((4 : ℝ) ^ 3) * ((Nat.choose 48 3) : ℝ))

theorem target_bound : target_pred (1125185) := by
  unfold target_pred
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
