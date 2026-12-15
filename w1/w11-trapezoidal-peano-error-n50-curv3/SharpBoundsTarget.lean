import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-trapezoidal-peano-error-n50-curv3/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-trapezoidal-peano-error-n50-curv3` — Numerical Analysis · Peano Quadrature Kernels):
    Discrete Trapezoidal Peano Kernel Error Constant on 50 Panels (Curvature M₂ = 3).
    Exact discrete trapezoidal Peano constant M₂·N(N²−1)/12 = 62475/2 across 50 panels, strictly improving midpoint-cap rectangle bound M₂·N²(N−1)/8 = 91875/2. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ f : ℕ → ℝ,
    f 0 = 0 → f 50 = 0 →
    (∀ j ∈ Finset.range 49, |f (j + 2) - 2 * f (j + 1) + f j| ≤ (3 : ℝ)) →
    |∑ j ∈ Finset.range 51, f j| ≤ C

theorem target_bound : target_pred (62475/2) := by
  refine ⟨by norm_num, ?_⟩
  intro f h0 hN hcurv
  let W (j : ℕ) : ℝ := (j : ℝ) * (50 - (j : ℝ)) / 2
  let G (j : ℕ) := W j * f (j+1) - W (j+1) * f j
  let D (j : ℕ) := f (j+2) - 2*f (j+1) + f j
  have hW (j : ℕ) (hj : j ∈ Finset.range 49) : 0 ≤ W (j+1) := by
    have hjN : (j+1 : ℕ) ≤ 50 := by
      have := Finset.mem_range.mp hj
      omega
    dsimp only [W]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hjN))) (by norm_num)
  have hG (j : ℕ) : W (j+1) * D j = (G (j+1)-G j) - f (j+1) := by
    simp only [W, G, D, Nat.cast_add, Nat.cast_one]
    ring
  have hG0 : G 0 = 0 := by norm_num [G,W,h0]
  have hGm : G 49 = 0 := by norm_num [G,W,hN]
  have hsum : (∑ j ∈ Finset.range 51, f j) = ∑ j ∈ Finset.range 49, f (j+1) := by
    rw [Finset.sum_range_succ f 50, hN, add_zero, Finset.sum_range_succ' f 49, h0, add_zero]
  have htel : (∑ j ∈ Finset.range 49, W (j+1)*D j) = -(∑ j ∈ Finset.range 51, f j) := by
    simp_rw [hG]
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub, hGm, hG0, sub_zero, zero_sub, hsum]
  let H (j : ℕ) : ℝ := (j : ℝ)*((j : ℝ)+1)*(3*50-2*(j : ℝ)-1)/12
  have hws : (∑ j ∈ Finset.range 49, W (j+1)) = 20825/2 := by
    calc
      _ = ∑ j ∈ Finset.range 49, (H (j+1)-H j) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [W, H, Nat.cast_add, Nat.cast_one]
        ring
      _ = _ := by rw [Finset.sum_range_sub]; norm_num [H]
  calc
    _ = |(∑ j ∈ Finset.range 49, W (j+1)*D j)| := by rw [htel, abs_neg]
    _ ≤ ∑ j ∈ Finset.range 49, |W (j+1)*D j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range 49, W (j+1)*(3 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_of_nonneg (hW j hj)]
      exact mul_le_mul_of_nonneg_left (hcurv j hj) (hW j hj)
    _ = _ := by rw [← Finset.sum_mul, hws]; norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
