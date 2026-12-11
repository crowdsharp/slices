import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ha/b68-hadamard-three-lines-convex/ (exclude .lake/) -/


namespace SharpBounds

/-- Riesz–Thorin / Hadamard geometric interpolation ceiling `a^(1-θ) * b^θ ≤ C * max a b` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b θ : ℝ, 0 < a → 0 < b → 0 ≤ θ → θ ≤ 1 →
    a ^ (1 - θ) * b ^ θ ≤ C * max a b

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, fun a b θ ha hb hθ h1 => ?_⟩
  let m := max a b
  have hm : 0 < m := ha.trans_le (le_max_left ..)
  calc
    _ ≤ m^(1-θ) * m^θ :=
      mul_le_mul (Real.rpow_le_rpow ha.le (le_max_left ..) (sub_nonneg.mpr h1))
        (Real.rpow_le_rpow hb.le (le_max_right ..) hθ) (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg hm.le _)
    _ = _ := by rw [← Real.rpow_add hm, sub_add_cancel, Real.rpow_one, one_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
