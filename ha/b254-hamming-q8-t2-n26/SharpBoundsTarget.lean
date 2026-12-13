import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ha/b254-hamming-q8-t2-n26/ (exclude .lake/) -/


namespace SharpBounds

/-- 8-ary Hamming Ball Volume V_8(26, 2) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (1 + (7 : ℝ) * (26 : ℝ) + ((7 : ℝ) ^ 2) * ((Nat.choose 26 2) : ℝ))

theorem target_bound : target_pred (16108) := by
  have h : Nat.choose 26 2 = 325 := by decide +kernel
  unfold target_pred
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
