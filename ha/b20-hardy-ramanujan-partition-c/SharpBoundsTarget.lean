/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b20-hardy-ramanujan-partition-c/ (or sharded slices/ha/b20-hardy-ramanujan-partition-c/; exclude .lake/) -/

import Mathlib

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Hardy–Ramanujan partition constant `π * √(2/3)` lies in
    a certified rational interval `[lo, hi]` (`lo, hi : ℚ`) of width `(hi : ℝ) - (lo : ℝ) ≤ W` (`≈ 2.56509966`). -/
def B20HardyRamanujanPartitionCBound (W : ℝ) : Prop :=
  ∃ (lo hi : ℚ),
    (lo : ℝ) ≤ Real.pi * Real.sqrt (2 / 3) ∧
    Real.pi * Real.sqrt (2 / 3) ≤ (hi : ℝ) ∧
    (hi : ℝ) - (lo : ℝ) ≤ W

end SharpBounds

namespace SharpBounds

theorem target_bound : B20HardyRamanujanPartitionCBound (1 / 10^19) := by
  refine ⟨25650996603237281910 / 10^19, 25650996603237281911 / 10^19, ?_, ?_, by norm_num⟩
  · have hl : 0.8164965809277260327324 ≤ Real.sqrt (2/3) := by
      apply Real.le_sqrt_of_sq_le
      norm_num
    have hp := mul_le_mul Real.pi_gt_d20.le hl (by norm_num) Real.pi_pos.le
    push_cast
    linarith
  · have hu : Real.sqrt (2/3) ≤ 0.8164965809277260327325 := by
      apply Real.sqrt_le_iff.mpr
      constructor <;> norm_num
    have hp := mul_le_mul Real.pi_lt_d20.le hu (Real.sqrt_nonneg _) (by norm_num)
    push_cast
    linarith

end SharpBounds
#print axioms SharpBounds.target_bound
