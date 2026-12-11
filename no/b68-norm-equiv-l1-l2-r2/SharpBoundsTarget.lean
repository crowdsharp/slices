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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/no/b68-norm-equiv-l1-l2-r2/ (exclude .lake/) -/


namespace SharpBounds

/-- Norm equivalence `||x||₁ ≤ √2 * ||x||₂` in `ℝ²` (`C = √2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x1 x2 : ℝ, |x1| + |x2| ≤ C * Real.sqrt (x1 ^ 2 + x2 ^ 2)

theorem target_bound : target_pred (707107 / 500000) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro x y
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))]
  have h : (|x| + |y|) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
    nlinarith only [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (add_nonneg (sq_nonneg x) (sq_nonneg y)))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
