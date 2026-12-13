import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-cauchy-secular-root-a1-1-a0-1122/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-cauchy-secular-root-a1-1-a0-1122` — Polynomial Algebra · Cauchy Secular Root Radii):
    Cauchy–Descartes Exact Secular Root Radius for |c₁| ≤ 1, |c₀| ≤ 1122 (R* = 34).
    A.-L. Cauchy's (1829) exact positive secular-equation root bound |x| ≤ 34 (solving R² − 1R − 1122 = 0), strictly tighter than Cauchy's coarse disk 1 + max(|c₁|,|c₀|) = 1123. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ c₁ c₀ x : ℝ,
    |c₁| ≤ (1 : ℝ) → |c₀| ≤ (1122 : ℝ) →
    x ^ 2 + c₁ * x + c₀ = 0 →
    |x| ≤ C

theorem target_bound : target_pred (34) := by
  refine ⟨by norm_num, ?_⟩
  intro c1 c0 x h1 h0 hx
  have he : -(x^2) = c1*x+c0 := by linarith only [hx]
  have htri : |x|^2 ≤ (1 : ℝ)*|x| + 1122 := by
    calc
      |x|^2 = |c1*x+c0| := by rw [← he, abs_neg, abs_of_nonneg (sq_nonneg x), sq_abs]
      _ ≤ |c1*x|+|c0| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) h0
  by_contra! hgt
  have hprod := mul_pos (sub_pos.mpr hgt)
    (show 0 < |x| + (33 : ℝ) by linarith only [hgt])
  nlinarith only [htri, hprod]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
