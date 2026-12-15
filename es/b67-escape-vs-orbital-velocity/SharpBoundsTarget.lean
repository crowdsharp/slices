/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under es/b67-escape-vs-orbital-velocity/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt

private theorem escape_ratio (mu r : ℝ) (hm : 0 < mu) (hr : 0 < r) :
    Real.sqrt (2 * mu / r) / Real.sqrt (mu / r) = Real.sqrt 2 := by
  have h : 0 < Real.sqrt (mu / r) := Real.sqrt_pos.2 (div_pos hm hr)
  rw [mul_div_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_div_cancel_right₀ _ h.ne']

namespace SharpBounds

/-- Escape-to-orbital velocity ratio `√(2*μ/r) / √(μ/r) ≥ C` for all `μ, r > 0` (`√2 ≈ 1.414213`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ mu r : ℝ, 0 < mu → 0 < r → C ≤ Real.sqrt (2 * mu / r) / Real.sqrt (mu / r)

theorem target_bound : target_pred (17677669529663688110021 / 12500000000000000000000) := by
  intro mu r hm hr
  rw [escape_ratio mu r hm hr]
  exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
