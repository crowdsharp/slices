module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/jo/b52-john-ellipsoid-d2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for John Ellipsoid Ratio of the 2D Unit Square `[-1,1]²`:
    `B_2(0, 1) ⊆ [-1,1]² ⊆ B_2(0, C)` (exact `C = √2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧
  (∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → |x| ≤ 1 ∧ |y| ≤ 1) ∧
  (∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → x ^ 2 + y ^ 2 ≤ C ^ 2)

theorem target_bound : target_pred (707107 / 500000) := by
  unfold target_pred
  refine ⟨by norm_num,?_,?_⟩
  · intro x y h
    constructor
    · apply (sq_le_sq₀ (abs_nonneg x) (by norm_num : (0:ℝ)≤1)).mp
      rw [sq_abs]
      nlinarith only [h,sq_nonneg y]
    · apply (sq_le_sq₀ (abs_nonneg y) (by norm_num : (0:ℝ)≤1)).mp
      rw [sq_abs]
      nlinarith only [h,sq_nonneg x]
  · intro x y hx hy
    have a := pow_le_pow_left₀ (abs_nonneg x) hx 2
    have b := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs] at a b
    nlinarith only [a,b]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
