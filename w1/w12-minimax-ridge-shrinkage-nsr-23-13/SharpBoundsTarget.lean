/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-minimax-ridge-shrinkage-nsr-23-13/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/- @donor: centered-ridge-risk | Bias and second-moment upper bound for scalar ridge shrinkage.
-/
private theorem ridge_risk {d n : ℕ} (θ : Fin d → ℝ) (prob : Fin n → ℝ)
    (ξ : Fin n → Fin d → ℝ) (w noise : ℝ)
    (hθ : (∑ i, (θ i)^2) ≤ 1)
    (hprob : (∑ s, prob s) = 1)
    (hcenter : ∀ i, (∑ s, prob s * ξ s i) = 0)
    (hnoise : (∑ s, prob s * (∑ i, (ξ s i)^2)) ≤ noise) :
    (∑ s, prob s * (∑ i, (w*(θ i+ξ s i)-θ i)^2)) ≤ (w-1)^2+w^2*noise := by
  have hexpand (s : Fin n) :
      (∑ i, (w*(θ i+ξ s i)-θ i)^2) =
        (w-1)^2*(∑ i, (θ i)^2) + w^2*(∑ i, (ξ s i)^2) +
          (2*w*(w-1))*(∑ i, θ i*ξ s i) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hcross : (∑ s, prob s * (∑ i, θ i*ξ s i)) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    calc
      _ = θ i * (∑ s, prob s*ξ s i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun s _ => by ring)
      _ = 0 := by rw [hcenter i, mul_zero]
  calc
    _ = ∑ s, (prob s*((w-1)^2*(∑ i, (θ i)^2)) +
        w^2*(prob s*(∑ i, (ξ s i)^2)) + (2*w*(w-1))*(prob s*(∑ i, θ i*ξ s i))) := by
      exact Finset.sum_congr rfl (fun s _ => by rw [hexpand]; ring)
    _ = (w-1)^2*(∑ i, (θ i)^2) + w^2*(∑ s, prob s*(∑ i, (ξ s i)^2)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, ← Finset.mul_sum, hprob, hcross]
      ring
    _ ≤ _ := by
      have hb := mul_le_mul_of_nonneg_left hθ (sq_nonneg (w-1))
      have hv := mul_le_mul_of_nonneg_left hnoise (sq_nonneg w)
      linarith only [hb, hv]

example {d n : ℕ} (θ : Fin d → ℝ) (prob : Fin n → ℝ) (ξ : Fin n → Fin d → ℝ)
    (hθ : (∑ i, (θ i)^2) ≤ 1) (hp : (∑ s, prob s) = 1)
    (hc : ∀ i, (∑ s, prob s*ξ s i) = 0)
    (hn : (∑ s, prob s*(∑ i, (ξ s i)^2)) ≤ 3) :
    (∑ s, prob s*(∑ i, ((1/4 : ℝ)*(θ i+ξ s i)-θ i)^2)) ≤ 3/4 := by
  have hh := ridge_risk θ prob ξ (1/4) 3 hθ hp hc hn
  norm_num at hh ⊢
  exact hh
/- @end_donor -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-minimax-ridge-shrinkage-nsr-23-13` — Statistical Learning · Minimax Ridge Shrinkage):
    Distribution-Free Minimax Tikhonov–Ridge Linear Shrinkage MSE Risk at Noise-to-Signal Ratio 23/13.
    Exact distribution-free minimax linear-shrinkage MSE risk σ²/(1+σ²) = 23/(23+13) = 23/36 at noise-to-signal ratio σ² = 23/13 > 1, strictly outperforming both OLS (risk 23/13) and the zero estimator (risk 1). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∃ w : ℝ, ∀ (d n : ℕ) (θ : Fin d → ℝ) (prob : Fin n → ℝ) (ξ : Fin n → Fin d → ℝ),
    (∑ i : Fin d, (θ i) ^ 2) ≤ (1 : ℝ) →
    (∀ s : Fin n, 0 ≤ prob s) → (∑ s : Fin n, prob s) = 1 →
    (∀ i : Fin d, (∑ s : Fin n, prob s * ξ s i) = 0) →
    (∑ s : Fin n, prob s * (∑ i : Fin d, (ξ s i) ^ 2)) ≤ ((23 : ℝ) / (13 : ℝ)) →
    (∑ s : Fin n, prob s * (∑ i : Fin d, (w * (θ i + ξ s i) - θ i) ^ 2)) ≤ C

theorem target_bound : target_pred (23/36) := by
  refine ⟨by norm_num, 13/36, ?_⟩
  intro d n θ prob ξ hθ _ hp hc hn
  norm_num at hn
  have hh := ridge_risk θ prob ξ (13/36) (23/13) hθ hp hc hn
  norm_num at hh ⊢
  exact hh

end SharpBounds

#print axioms SharpBounds.target_bound
