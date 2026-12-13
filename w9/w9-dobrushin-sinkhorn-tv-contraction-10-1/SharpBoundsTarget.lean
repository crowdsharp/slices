import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-dobrushin-sinkhorn-tv-contraction-10-1/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-dobrushin-sinkhorn-tv-contraction-10-1` — Optimal Transport & Ergodic Theory · Dobrushin Contraction):
    Dobrushin–Birkhoff Total-Variation Contraction Coefficient for Kernel Ratio γ = 10/1.
    Exact Dobrushin / Birkhoff–Hopf L¹ contraction factor (γ−1)/(γ+1) = 9/11 for binary symmetric transition/Sinkhorn scaling kernels with entry ratio γ = 10/1, strictly below non-expansiveness 1. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ u₁ u₂ v₁ v₂ : ℝ,
    u₁ + u₂ = v₁ + v₂ →
    |( (10 : ℝ) * (u₁ - v₁) + (1 : ℝ) * (u₂ - v₂) ) / (11 : ℝ)| +
    |( (1 : ℝ) * (u₁ - v₁) + (10 : ℝ) * (u₂ - v₂) ) / (11 : ℝ)| ≤
      C * (|u₁ - v₁| + |u₂ - v₂|)

theorem target_bound : target_pred (9/11) := by
  refine ⟨by norm_num, ?_⟩
  intro u1 u2 v1 v2 he
  have hdiff : u2-v2 = -(u1-v1) := by linarith only [he]
  rw [hdiff]
  have hleft : (10*(u1-v1) + 1*(-(u1-v1))) / 11 = (9/11: ℝ)*(u1-v1) := by ring
  have hright : (1*(u1-v1) + 10*(-(u1-v1))) / 11 = -((9/11: ℝ)*(u1-v1)) := by ring
  have hc : 0 ≤ (9/11: ℝ) := by norm_num
  rw [hleft,hright]
  simp only [abs_neg,abs_mul,abs_of_nonneg hc,mul_add,le_refl]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
