import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-chebyshev-2step-krylov-mu7-l24` — Numerical Linear Algebra · Krylov & Conjugate Gradient):
    Two-Step Chebyshev–Krylov Residual Contraction Factor on Spectrum [7, 24].
    Exact 2-step Conjugate-Gradient / Chebyshev residual contraction (L−μ)²/(L²+6Lμ+μ²) = 289/1633 on [7, 24], strictly beating two constant-step Polyak–GD iterations ((L−μ)/(L+μ))² = 289/961. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∃ c₁ c₂ : ℝ,
    ∀ x : ℝ, (7 : ℝ) ≤ x → x ≤ (24 : ℝ) →
      |1 + c₁ * x + c₂ * x ^ 2| ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (289/1633 : ℝ) := by
  refine ⟨by norm_num, (-248/1633 : ℝ), (8/1633 : ℝ), ?_⟩
  intro x hx hy
  apply abs_le.mpr
  constructor
  · nlinarith only [sq_nonneg (x - (31/2 : ℝ))]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) :
    (289/1633 : ℝ) ≤ C := by
  obtain ⟨_, u, v, huv⟩ := h
  have hL := (abs_le.mp (huv 7 (by norm_num) (by norm_num))).2
  have hM := (abs_le.mp (huv (31/2) (by norm_num) (by norm_num))).1
  have hR := (abs_le.mp (huv 24 (by norm_num) (by norm_num))).2
  norm_num at hL hM hR
  linarith only [hL,hM,hR]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
