import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w12-minimax-ridge-shrinkage-risk-nsr-8`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w12-minimax-ridge-shrinkage-risk-nsr-8/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Summit (`summit-w12-minimax-ridge-shrinkage-risk-nsr-8`, `S-2248`):
    Distribution-Free All-(d, n) Minimax Tikhonov–Ridge Shrinkage MSE Theorem (NSR = 8).
    Proves that James–Stein/Tikhonov shrinkage w* = 1/9 achieves universal distribution-free minimax MSE ≤ 8/9 across all dimensions d and zero-mean noise laws.
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w12-minimax-ridge-shrinkage-risk-nsr-8/`. -/
def target_conjecture : Prop :=
  ∀ (d n : ℕ) (θ : Fin d → ℝ) (prob : Fin n → ℝ) (ξ : Fin n → Fin d → ℝ),
    (∑ i : Fin d, (θ i) ^ 2) ≤ (1 : ℝ) →
    (∀ s : Fin n, 0 ≤ prob s) → (∑ s : Fin n, prob s) = 1 →
    (∀ i : Fin d, (∑ s : Fin n, prob s * ξ s i) = 0) →
    (∑ s : Fin n, prob s * (∑ i : Fin d, (ξ s i) ^ 2)) ≤ (8 : ℝ) →
    (∑ s : Fin n, prob s * (∑ i : Fin d, (((1 : ℝ) / (9 : ℝ)) * (θ i + ξ s i) - θ i) ^ 2)) ≤ ((8 : ℝ) / (9 : ℝ))

theorem target_theorem : target_conjecture := by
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
      (∑ i : Fin d, ((1/9 : ℝ) * (θ i + ξ s i) - θ i)^2) =
        (64/81 : ℝ) * B + (1/81 : ℝ) * V s + (-16/81 : ℝ) * X s := by
    simp only [B, V, X, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    _ = ∑ s : Fin n, (prob s * ((64/81 : ℝ) * B) +
          (1/81 : ℝ) * (prob s * V s) + (-16/81 : ℝ) * (prob s * X s)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [hexpand]
      ring
    _ = (64/81 : ℝ) * B + (1/81 : ℝ) * (∑ s : Fin n, prob s * V s) := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hmass, hcross, one_mul, mul_zero, add_zero]
    _ ≤ _ := by
      dsimp only [B, V]
      nlinarith only [hsignal, hnoise]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
