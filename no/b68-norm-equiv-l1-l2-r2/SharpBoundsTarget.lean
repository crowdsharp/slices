/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under no/b68-norm-equiv-l1-l2-r2/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Norm equivalence `||x||₁ ≤ √2 * ||x||₂` in `ℝ²` (`C = √2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x1 x2 : ℝ, |x1| + |x2| ≤ C * Real.sqrt (x1 ^ 2 + x2 ^ 2)

theorem target_bound : target_pred (1.4142135623730950488017) := by
  refine ⟨by norm_num,?_⟩
  intro x y
  let S := x^2+y^2
  have hs : 0 ≤ S := by dsimp [S]; positivity
  have hh : (|x| + |y|)^2 ≤ 2*S := by
    have he := sq_nonneg (|x|-|y|)
    have hx := sq_abs x
    have hy := sq_abs y
    dsimp [S]
    nlinarith only [he,hx,hy]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  change (|x| + |y|)^2 ≤ ((1.4142135623730950488017 : ℝ)*Real.sqrt S)^2
  rw [mul_pow,Real.sq_sqrt hs]
  exact hh.trans (mul_le_mul_of_nonneg_right (by norm_num) hs)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
