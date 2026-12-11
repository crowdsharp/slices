import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cu/b74-cubic-hermite-error-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Cubic Hermite interpolation error constant: `x^2 * (1 - x)^2 / 24 ≤ C` on `[0, 1]` (`1/384`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ^ 2 * (1 - x) ^ 2 / 24 ≤ C

theorem target_bound : target_pred (1/384) := by
  intro x hx hx'
  have hh : x*(1-x) ≤ 1/4 := by nlinarith only [sq_nonneg (x-1/2)]
  have hsq := pow_le_pow_left₀ (mul_nonneg hx (sub_nonneg.mpr hx')) hh 2
  rw [mul_pow] at hsq
  linarith only [hsq]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
