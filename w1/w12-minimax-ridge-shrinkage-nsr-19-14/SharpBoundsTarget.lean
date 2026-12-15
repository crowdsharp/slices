import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-minimax-ridge-shrinkage-nsr-19-14/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-minimax-ridge-shrinkage-nsr-19-14` — Statistical Learning · Minimax Ridge Shrinkage):
    Distribution-Free Minimax Tikhonov–Ridge Linear Shrinkage MSE Risk at Noise-to-Signal Ratio 19/14.
    Exact distribution-free minimax linear-shrinkage MSE risk σ²/(1+σ²) = 19/(19+14) = 19/33 at noise-to-signal ratio σ² = 19/14 > 1, strictly outperforming both OLS (risk 19/14) and the zero estimator (risk 1). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∃ w : ℝ, ∀ (d n : ℕ) (θ : Fin d → ℝ) (prob : Fin n → ℝ) (ξ : Fin n → Fin d → ℝ),
    (∑ i : Fin d, (θ i) ^ 2) ≤ (1 : ℝ) →
    (∀ s : Fin n, 0 ≤ prob s) → (∑ s : Fin n, prob s) = 1 →
    (∀ i : Fin d, (∑ s : Fin n, prob s * ξ s i) = 0) →
    (∑ s : Fin n, prob s * (∑ i : Fin d, (ξ s i) ^ 2)) ≤ ((19 : ℝ) / (14 : ℝ)) →
    (∑ s : Fin n, prob s * (∑ i : Fin d, (w * (θ i + ξ s i) - θ i) ^ 2)) ≤ C

theorem target_bound : target_pred (19/33) := by
  refine ⟨by norm_num, (14/33 : ℝ), ?_⟩
  intro d n θ prob ξ hsignal _ hmass hmean hnoise
  let B : ℝ := ∑ i : Fin d, (θ i)^2
  let V (s : Fin n) : ℝ := ∑ i : Fin d, (ξ s i)^2
  let X (s : Fin n) : ℝ := ∑ i : Fin d, θ i * ξ s i
  have hcross : (∑ s : Fin n, prob s * X s) = 0 := by
    calc
      _ = ∑ i : Fin d, θ i * (∑ s : Fin n, prob s * ξ s i) := by
        simp only [X, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by simp only [hmean, mul_zero, Finset.sum_const_zero]
  have hexpand (s : Fin n) :
      (∑ i : Fin d, ((14/33 : ℝ) * (θ i + ξ s i) - θ i)^2) =
        (361/1089 : ℝ) * B + (196/1089 : ℝ) * V s + (-532/1089 : ℝ) * X s := by
    simp only [B, V, X, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    _ = ∑ s : Fin n, (prob s * ((361/1089 : ℝ) * B) +
          (196/1089 : ℝ) * (prob s * V s) + (-532/1089 : ℝ) * (prob s * X s)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [hexpand]
      ring
    _ = (361/1089 : ℝ) * B + (196/1089 : ℝ) * (∑ s : Fin n, prob s * V s) := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hmass, hcross, one_mul, mul_zero, add_zero]
    _ ≤ _ := by
      dsimp only [B, V]
      nlinarith only [hsignal, hnoise]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
