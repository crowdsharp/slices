import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ba/b68-banach-alaoglu-dual-unit-ball/ (exclude .lake/) -/


namespace SharpBounds

/-- Unit-ball dual pairing ceiling in `ℝ²`: `f1^2+f2^2 ≤ 1 ∧ x1^2+x2^2 ≤ 1 → |f1*x1 + f2*x2| ≤ C` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ f1 f2 x1 x2 : ℝ, f1^2 + f2^2 ≤ 1 → x1^2 + x2^2 ≤ 1 → |f1 * x1 + f2 * x2| ≤ C

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro f₁ f₂ x₁ x₂ hf hx
  have h := mul_le_mul hf hx (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num : (0 : ℝ) ≤ 1)
  have hh : (f₁ * x₁ + f₂ * x₂) ^ 2 ≤ 1 := by nlinarith only [h, sq_nonneg (f₁ * x₂ - f₂ * x₁)]
  rw [abs_le]
  constructor <;> nlinarith only [hh]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
