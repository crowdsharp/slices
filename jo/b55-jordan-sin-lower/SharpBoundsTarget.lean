/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under jo/b55-jordan-sin-lower/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Jordan's Inequality on `[0, π/2]`:
    `C · x ≤ sin x` (exact `C = 2 / π`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ Real.pi / 2 → C * x ≤ Real.sin x

theorem target_bound : target_pred 0.63661977236758134307 := by
  intro x hx hxp
  have hc : (0.63661977236758134307 : ℝ) ≤ 2 / Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).2
    calc
      _ ≤ (0.63661977236758134307 : ℝ) * 3.14159265358979323847 :=
        mul_le_mul_of_nonneg_left Real.pi_lt_d20.le (by norm_num)
      _ ≤ 2 := by norm_num
  exact (mul_le_mul_of_nonneg_right hc hx).trans (Real.mul_le_sin hx hxp)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
