import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-roughgarden-affine-lambda-at-mu-10-43/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-roughgarden-affine-lambda-at-mu-10-43` — Algorithmic Game Theory · Roughgarden Smoothness):
    Roughgarden Affine Congestion Optimal Smoothness Parameter λ*(μ) at μ = 10/43.
    Exact Roughgarden (STOC 2009) (λ, μ)-smoothness parameter λ*(μ) = 1/(4μ) = 43/40 for affine congestion networks at μ = 10/43 ≤ 1/4, improving standard AM-GM factor 1/(2μ) = 43/20 by 2×. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (m : ℕ) (a b x y : Fin m → ℝ),
    (∀ e : Fin m, 0 ≤ a e ∧ 0 ≤ b e ∧ 0 ≤ x e ∧ 0 ≤ y e) →
    (∑ e : Fin m, y e * (a e * x e + b e)) ≤
      C * (∑ e : Fin m, y e * (a e * y e + b e)) + ((10 : ℝ) / (43 : ℝ)) * (∑ e : Fin m, x e * (a e * x e + b e))

theorem target_bound : target_pred (43/40) := by
  refine ⟨by norm_num, ?_⟩
  intro m a b x y h
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  obtain ⟨ha, hb, hx, hy⟩ := h e
  have hs := mul_nonneg ha (sq_nonneg (x e - (43/20 : ℝ) * y e))
  have hbX := mul_nonneg hb hx
  have hbY := mul_nonneg hb hy
  nlinarith only [hs, hbX, hbY]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
