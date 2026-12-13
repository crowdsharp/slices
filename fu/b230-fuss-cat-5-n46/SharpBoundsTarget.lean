import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fu/b230-fuss-cat-5-n46/ (exclude .lake/) -/


namespace SharpBounds

/-- 5-ary Fuss–Catalan Number C^(5)_46 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (5 * 46) 46) : ℝ) / ((4 * 46 + 1) : ℝ))

theorem target_bound : target_pred (34201954891989770613989944711012002212306193480) := by
  unfold target_pred
  have h : Nat.choose (5*46) 46 = 6327361655018107563588139771537220409276645793800 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
