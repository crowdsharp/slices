module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/no/b68-norm-equiv-l2-linf-r2/ (exclude .lake/) -/


namespace SharpBounds

/-- Norm equivalence `||x||₂ ≤ √2 * ||x||_∞` in `ℝ²` (`C = √2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x1 x2 : ℝ, Real.sqrt (x1 ^ 2 + x2 ^ 2) ≤ C * max |x1| |x2|

theorem target_bound : target_pred (707107 / 500000) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro x y
  rw [Real.sqrt_le_iff]
  let m := max |x| |y|
  have hm : 0 ≤ m := (abs_nonneg x).trans (le_max_left _ _)
  refine ⟨mul_nonneg (by norm_num) hm, ?_⟩
  have hx := pow_le_pow_left₀ (abs_nonneg x) (le_max_left |x| |y|) 2
  have hy := pow_le_pow_left₀ (abs_nonneg y) (le_max_right |x| |y|) 2
  simp only [sq_abs] at hx hy
  have h : x ^ 2 + y ^ 2 ≤ 2 * m ^ 2 := by linarith only [hx, hy]
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg m))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
