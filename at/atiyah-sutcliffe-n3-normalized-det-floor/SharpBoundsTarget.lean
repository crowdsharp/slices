import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.AtiyahSutcliffeN3NormalizedDetFloorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : AtiyahSutcliffeN3NormalizedDetFloorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/at/atiyah-sutcliffe-n3-normalized-det-floor/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Atiyah (2001) n = 3 Triangle Normalized Configuration Determinant Lower Bound (|D₃(x₁, x₂, x₃)| ≥ C = 1) (`atiyah-sutcliffe-n3-normalized-det-floor`):
    Exact sharp lower bound C = 1 on Atiyah's 3-point configuration determinant cos^2(A/2) + cos^2(B/2) + cos^2(C/2) - 1. -/
def AtiyahSutcliffeN3NormalizedDetFloorBound (C : ℝ) : Prop :=
  ∀ α β γ : ℝ,
    0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = Real.pi →
    C ≤ ((Real.cos (α / 2)) ^ 2) + ((Real.cos (β / 2)) ^ 2) + ((Real.cos (γ / 2)) ^ 2) - 1

theorem target_bound : AtiyahSutcliffeN3NormalizedDetFloorBound (1) := by
  intro a b c ha hb hc hsum
  let x := a / 2
  let y := b / 2
  let z := c / 2
  have h : z = Real.pi / 2 - (x + y) := by dsimp only [x,y,z]; linarith only [hsum]
  have hx : 0 ≤ x := by dsimp only [x]; linarith only [ha]
  have hy : 0 ≤ y := by dsimp only [y]; linarith only [hb]
  have hz : 0 ≤ z := by dsimp only [z]; linarith only [hc]
  have hxy : x + y ≤ Real.pi / 2 := by linarith only [h,hz]
  have h₁ : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith only [hy,hxy,Real.pi_pos])
  have h₂ : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy (by linarith only [hx,hxy,Real.pi_pos])
  have h₃ : 0 ≤ Real.cos (x + y) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [hx,hy,Real.pi_pos], hxy⟩
  have htrig : (Real.sin (x+y))^2 - (Real.sin x)^2 - (Real.sin y)^2 =
      2 * Real.sin x * Real.sin y * Real.cos (x+y) := by
    rw [Real.sin_add, Real.cos_add]
    linear_combination (Real.sin x)^2 * Real.sin_sq_add_cos_sq y +
      (Real.sin y)^2 * Real.sin_sq_add_cos_sq x
  have hpos : 0 ≤ 2 * Real.sin x * Real.sin y * Real.cos (x+y) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h₁) h₂) h₃
  change (1 : ℝ) ≤ (Real.cos x)^2 + (Real.cos y)^2 + (Real.cos z)^2 - 1
  rw [h, Real.cos_pi_div_two_sub]
  linarith only [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y, htrig, hpos]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
