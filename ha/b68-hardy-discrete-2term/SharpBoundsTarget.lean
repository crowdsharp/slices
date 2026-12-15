/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ha/b68-hardy-discrete-2term/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- 2-term discrete Hardy L² bound: `a1^2 + ((a1 + a2)/2)^2 ≤ C * (a1^2 + a2^2)` (`C = 4` universal, sharp `(3+√5)/4 ≈ 1.309`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a1 a2 : ℝ, a1 ^ 2 + ((a1 + a2) / 2) ^ 2 ≤ C * (a1 ^ 2 + a2 ^ 2)

theorem target_bound : target_pred (1.3090169943749474241023) := by
  refine ⟨by norm_num,?_⟩
  intro a b
  let C : ℝ := 1.3090169943749474241023
  let d := 4*C-5
  have hd : 0 < d := by norm_num [d,C]
  have hdet : 0 ≤ d*(4*C-1)-1 := by norm_num [d,C]
  have hsq := add_nonneg (sq_nonneg (d*a-b)) (mul_nonneg hdet (sq_nonneg b))
  have he : 0 ≤ 4*d*(C*(a^2+b^2)-a^2-((a+b)/2)^2) := by
    convert hsq using 1
    dsimp [d]
    ring
  have hp : 0 ≤ C*(a^2+b^2)-a^2-((a+b)/2)^2 :=
    nonneg_of_mul_nonneg_right (by simpa only [mul_comm, mul_left_comm, mul_assoc] using he)
      (mul_pos (by norm_num : (0 : ℝ) < 4) hd)
  linarith only [hp]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
