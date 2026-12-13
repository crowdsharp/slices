import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ma/b71-max-modulus-quadratic-disk/ (exclude .lake/) -/


namespace SharpBounds

/-- Maximum modulus bound for quadratics on the unit disk (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b c z : ℂ, ‖z‖ ≤ 1 → ‖a * z ^ 2 + b * z + c‖ ≤ C * (‖a‖ + ‖b‖ + ‖c‖)

theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one, ?_⟩
  intro a b c z hz
  rw [one_mul]
  have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z, mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz)]
  calc
    _ ≤ ‖a * z ^ 2 + b * z‖ + ‖c‖ := norm_add_le _ _
    _ ≤ (‖a * z ^ 2‖ + ‖b * z‖) + ‖c‖ := add_le_add_left (norm_add_le _ _) _
    _ = (‖a‖ * ‖z‖ ^ 2 + ‖b‖ * ‖z‖) + ‖c‖ := by rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_pow]
    _ ≤ _ := by
      exact add_le_add_left (add_le_add
        (mul_le_of_le_one_right (norm_nonneg a) hz2)
        (mul_le_of_le_one_right (norm_nonneg b) hz)) _

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
