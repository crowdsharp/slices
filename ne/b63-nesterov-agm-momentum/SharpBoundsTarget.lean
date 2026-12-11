/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ne/b63-nesterov-agm-momentum/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Nesterov acceleration step comparison: `1 / k^2 ≤ C * (4 / (k + 1)^2)` for all `k ≥ 1` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    (1 : ℝ) / ((k : ℝ) ^ 2) ≤ C * (4 / (((k : ℝ) + 1) ^ 2))

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro k hk
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have kp : (0 : ℝ) < (k : ℝ) := by linarith
  rw [one_mul]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hbase : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (k : ℝ) + 1) hbase 2
  nlinarith only [hp]

#print axioms target_bound

end SharpBounds
