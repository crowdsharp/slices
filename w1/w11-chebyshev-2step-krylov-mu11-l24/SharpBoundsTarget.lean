import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-chebyshev-2step-krylov-mu11-l24/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-chebyshev-2step-krylov-mu11-l24` — Numerical Linear Algebra · Krylov & Conjugate Gradient):
    Two-Step Chebyshev–Krylov Residual Contraction Factor on Spectrum [11, 24].
    Exact 2-step Conjugate-Gradient / Chebyshev residual contraction (L−μ)²/(L²+6Lμ+μ²) = 169/2281 on [11, 24], strictly beating two constant-step Polyak–GD iterations ((L−μ)/(L+μ))² = 169/1225. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∃ c₁ c₂ : ℝ,
    ∀ x : ℝ, (11 : ℝ) ≤ x → x ≤ (24 : ℝ) →
      |1 + c₁ * x + c₂ * x ^ 2| ≤ C

theorem target_bound : target_pred (169/2281) := by
  refine ⟨by norm_num, (-280/2281 : ℝ), (8/2281 : ℝ), ?_⟩
  intro x hlo hhi
  apply abs_le.mpr
  constructor
  · nlinarith only [sq_nonneg (2*x-(35 : ℝ))]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
