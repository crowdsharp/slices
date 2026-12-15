import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under la/b348-lah-k2-n29/ (exclude .lake/) -/


namespace SharpBounds

/-- Unsigned Lah Number L(29, 2) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (29 - 1) (2 - 1)) : ℝ) * ((Nat.factorial 29) : ℝ) / ((Nat.factorial 2) : ℝ))

theorem target_bound : target_pred (123784667912355827363610624000000) := by
  unfold target_pred
  have hc : Nat.choose (29 - 1) (2 - 1) = 28 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  have hfac29 : Nat.factorial 29 = 8841761993739701954543616000000 := rfl
  have hk : Nat.factorial 2 = 2 := rfl
  rw [hc, hfac29, hk]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
