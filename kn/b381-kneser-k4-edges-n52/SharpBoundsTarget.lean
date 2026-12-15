import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under kn/b381-kneser-k4-edges-n52/ (exclude .lake/) -/


namespace SharpBounds

/-- Kneser Graph KG(n, 4) Edge Count at n = 52 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose 52 4) : ℝ) * ((Nat.choose (52 - 4) 4) : ℝ) / 2)

theorem target_bound : target_pred (26338835250) := by
  unfold target_pred
  have hbin1 : Nat.choose 52 4 = 270725 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  have hbin2 : Nat.choose 48 4 = 194580 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [hbin1, hbin2]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
