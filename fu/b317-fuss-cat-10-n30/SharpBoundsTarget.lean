import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fu/b317-fuss-cat-10-n30/ (exclude .lake/) -/


namespace SharpBounds

/-- 10-ary Fuss–Catalan C^(10)_30 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (10 * 30) 30) : ℝ) / ((9 * 30 + 1) : ℝ))

theorem target_bound : target_pred (639089395384736210457971239482408898160) := by
  unfold target_pred
  have h : Nat.choose (10*30) 30 = 173193226149263513034110205899732811401360 := by
    simp only [Nat.choose_eq_fast_choose]
    decide +kernel
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
