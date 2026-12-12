import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under sp/b68-spectral-radius-le-frob/ (exclude .lake/) -/


namespace SharpBounds

/-- Spectral radius bounded by Frobenius norm for 2×2 real matrices (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b c d x y lam : ℝ, (x ≠ 0 ∨ y ≠ 0) →
    a * x + b * y = lam * x → c * x + d * y = lam * y →
    |lam| ≤ C * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro a b c d x y lam h h₁ h₂
  rw [one_mul]
  have hx : 0 < x ^ 2 + y ^ 2 := by
    rcases h with hx | hy
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  have hu : (lam * x) ^ 2 ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by
    rw [← h₁]
    nlinarith only [sq_nonneg (a * y - b * x)]
  have hv : (lam * y) ^ 2 ≤ (c ^ 2 + d ^ 2) * (x ^ 2 + y ^ 2) := by
    rw [← h₂]
    nlinarith only [sq_nonneg (c * y - d * x)]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  apply le_of_mul_le_mul_right ?_ hx
  nlinarith only [hu, hv]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
