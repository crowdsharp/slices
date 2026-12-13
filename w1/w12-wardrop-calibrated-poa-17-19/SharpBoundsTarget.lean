import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-wardrop-calibrated-poa-17-19/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-wardrop-calibrated-poa-17-19` — Algorithmic Game Theory · Network Routing Equilibria):
    Calibrated Wardrop Affine Congestion Price of Anarchy at Congestion-to-Free-Flow Ratio 19/17.
    Exact calibrated Wardrop Price of Anarchy 4(p+q)/(3p+4q) = 144/125 when congestion delay b_e x_e is at most (19/17) times free-flow delay a_e, strictly sharpening Roughgarden & Tardos's uncalibrated 4/3 bound. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (a b x y : Fin n → ℝ),
    (∀ e : Fin n, 0 ≤ a e ∧ 0 ≤ b e ∧ 0 ≤ x e ∧ 0 ≤ y e ∧ (17 : ℝ) * b e * x e ≤ (19 : ℝ) * a e) →
    (∑ e : Fin n, (a e + b e * x e) * x e) ≤ (∑ e : Fin n, (a e + b e * x e) * y e) →
    (∑ e : Fin n, (a e + b e * x e) * x e) ≤ C * (∑ e : Fin n, (a e + b e * y e) * y e)

theorem target_bound : target_pred (144/125) := by
  refine ⟨by norm_num, ?_⟩
  intro n a b x y h hVI
  have hsmooth : (∑ i : Fin n, (a i + b i*x i)*y i) ≤
      (∑ i : Fin n, (a i + b i*y i)*y i) + (1/4 : ℝ)*(∑ i : Fin n, b i*(x i)^2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [mul_nonneg (h i).2.1 (sq_nonneg (x i-2*y i))]
  have hcal : (36 : ℝ)*(∑ i : Fin n, b i*(x i)^2) ≤
      (19 : ℝ)*(∑ i : Fin n, (a i+b i*x i)*x i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [mul_le_mul_of_nonneg_right (h i).2.2.2.2 (h i).2.2.1]
  nlinarith only [hVI, hsmooth, hcal]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
