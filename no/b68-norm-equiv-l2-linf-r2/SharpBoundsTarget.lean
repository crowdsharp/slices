/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under no/b68-norm-equiv-l2-linf-r2/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Norm equivalence `||x||₂ ≤ √2 * ||x||_∞` in `ℝ²` (`C = √2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x1 x2 : ℝ, Real.sqrt (x1 ^ 2 + x2 ^ 2) ≤ C * max |x1| |x2|

theorem target_bound : target_pred (1.4142135623730950488017) := by
  refine ⟨by norm_num,?_⟩
  intro x y
  let M := max |x| |y|
  have hm : 0 ≤ M := (abs_nonneg x).trans (le_max_left _ _)
  have hx : x^2 ≤ M^2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have hy : y^2 ≤ M^2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  change x^2+y^2 ≤ ((1.4142135623730950488017 : ℝ)*M)^2
  have hC := mul_nonneg (show 0 ≤ (1.4142135623730950488017 : ℝ)^2 - 2 by norm_num) (sq_nonneg M)
  nlinarith only [hx,hy,hC]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
