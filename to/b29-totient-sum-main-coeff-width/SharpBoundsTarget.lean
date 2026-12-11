import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/to/b29-totient-sum-main-coeff-width/ (exclude .lake/) -/


namespace SharpBounds

/-- Certified rational interval enclosure `[lo, hi]` (`lo, hi : ℚ`) of width `≤ W` for `3 / π²`. -/
def target_pred (W : ℝ) : Prop :=
  0 < W ∧ ∃ (lo hi : ℚ),
    (lo : ℝ) ≤ 3 / Real.pi ^ 2 ∧ 3 / Real.pi ^ 2 ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

theorem target_bound : target_pred (1/10000000000000000000) := by
  refine ⟨by norm_num, (3039635509270133143:ℚ)/10000000000000000000,
    (3039635509270133144:ℚ)/10000000000000000000,?_,?_,by norm_num⟩
  · apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).2
    have h := (sq_le_sq₀ Real.pi_pos.le (by norm_num)).2 Real.pi_lt_d20.le
    norm_num at *
    linarith
  · apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).2
    have h := (sq_le_sq₀ (by norm_num) Real.pi_pos.le).2 Real.pi_gt_d20.le
    norm_num at *
    linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
