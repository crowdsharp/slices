module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/b60-gaussian-tail-komatsu-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Komatsu–Gordon rational comparison: `∀ x ≥ 0, C * (x / (x^2 + 1)) ≤ 2 / (x + Real.sqrt (x^2 + 4))` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x →
    C * (x / (x ^ 2 + 1)) ≤ 2 / (x + Real.sqrt (x ^ 2 + 4))

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro x hx
  let s := Real.sqrt (x^2 + 4)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hss : s^2 = x^2 + 4 := Real.sq_sqrt (by positivity)
  have hp : x * s ≤ x^2 + 2 := by
    apply (sq_le_sq₀ (mul_nonneg hx hs.le) (by positivity)).mp
    rw [mul_pow, hss]
    nlinarith
  change 1 * (x / (x^2+1)) ≤ 2 / (x+s)
  rw [one_mul]
  apply (le_div_iff₀ (add_pos_of_nonneg_of_pos hx hs)).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (show 0 < x^2+1 by positivity)).mpr
  nlinarith only [hp]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
