import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorial.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mu/b336-multinom5-n24/ (exclude .lake/) -/


namespace SharpBounds

/-- Central 5-Multinomial (5·24)!/(24!)^5 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.factorial (5 * 24)) : ℝ) / (((Nat.factorial 24) : ℝ) ^ 5))

theorem target_bound : target_pred (72755444168359390781419086354177426080495033866603529785192512490019730225000000) := by
  unfold target_pred
  norm_num [Nat.factorial_succ]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
