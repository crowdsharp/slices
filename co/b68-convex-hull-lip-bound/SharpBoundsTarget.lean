import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under co/b68-convex-hull-lip-bound/ (exclude .lake/) -/


namespace SharpBounds

/-- Convexity of the Euclidean ball in `ℝ²`: `||t*x + (1-t)*y||₂ ≤ C * max ||x||₂ ||y||₂` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ t x1 x2 y1 y2 : ℝ, 0 ≤ t → t ≤ 1 →
    Real.sqrt ((t * x1 + (1 - t) * y1) ^ 2 + (t * x2 + (1 - t) * y2) ^ 2) ≤
      C * max (Real.sqrt (x1 ^ 2 + x2 ^ 2)) (Real.sqrt (y1 ^ 2 + y2 ^ 2))

private theorem ball_cs (a b c d : ℝ) :
    a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_mul (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  apply Real.le_sqrt_of_sq_le
  nlinarith only [sq_nonneg (a * d - b * c)]

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro t x₁ x₂ y₁ y₂ ht h₁
  rw [one_mul]
  let X := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
  let Y := Real.sqrt (y₁ ^ 2 + y₂ ^ 2)
  let M := max X Y
  have hx : X ≤ M := le_max_left _ _
  have hy : Y ≤ M := le_max_right _ _
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hM : 0 ≤ M := hX.trans hx
  have hxx : x₁ ^ 2 + x₂ ^ 2 ≤ M ^ 2 :=
    (Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))).symm.trans_le (pow_le_pow_left₀ hX hx 2)
  have hyy : y₁ ^ 2 + y₂ ^ 2 ≤ M ^ 2 :=
    (Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))).symm.trans_le (pow_le_pow_left₀ hY hy 2)
  have hxy : x₁ * y₁ + x₂ * y₂ ≤ M ^ 2 := by
    apply (ball_cs x₁ x₂ y₁ y₂).trans
    change X * Y ≤ M ^ 2
    rw [pow_two]
    exact mul_le_mul hx hy hY hM
  apply Real.sqrt_le_iff.mpr ⟨hM, ?_⟩
  have a := mul_le_mul_of_nonneg_left hxx (sq_nonneg t)
  have b := mul_le_mul_of_nonneg_left hxy
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht) (sub_nonneg.mpr h₁))
  have c := mul_le_mul_of_nonneg_left hyy (sq_nonneg (1 - t))
  nlinarith only [a, b, c]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
