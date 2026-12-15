import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fu/b315-fuss-cat-8-n50/ (exclude .lake/) -/


namespace SharpBounds

/-- 8-ary Fuss–Catalan C^(8)_50 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (8 * 50) 50) : ℝ) / ((7 * 50 + 1) : ℝ))

theorem target_bound : target_pred (48535328406639890082392785065731274481306542594303594758893120) := by
  unfold target_pred
  have h : Nat.choose (8*50) 50 = 17035900270730601418919867558071677342938596450600561760371485120 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
