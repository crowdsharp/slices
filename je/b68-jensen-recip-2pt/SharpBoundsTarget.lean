import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.FieldSimp

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under je/b68-jensen-recip-2pt/ (exclude .lake/) -/


namespace SharpBounds

/-- Convexity of `1/x` (HM ≤ AM): `2 / (a + b) ≤ C * ((1 / a + 1 / b) / 2)` for `a, b > 0` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b : ℝ, 0 < a → 0 < b → 2 / (a + b) ≤ C * ((1 / a + 1 / b) / 2)

theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one,?_⟩
  intro a b ha hb
  rw [one_mul]
  have hd := add_pos ha hb
  have he : (1/a+1/b)/2-2/(a+b) = (a-b)^2/(2*a*b*(a+b)) := by
    field_simp [ha.ne',hb.ne',hd.ne']
    ring
  have hn := div_nonneg (sq_nonneg (a-b))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha.le) hb.le) hd.le)
  rw [← he] at hn
  exact sub_nonneg.mp hn

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
