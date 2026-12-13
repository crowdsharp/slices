import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- @donor: discrete-trapezoidal-peano-identity | Exact second-difference representation of a discrete trapezoidal sum. -/
noncomputable def crowdPeanoWeight (n j : ℕ) : ℝ :=
  ((j : ℝ) + 1) * ((n : ℝ) + 1 - j) / 2

private theorem crowd_peano_first_moment (n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range n, ((j : ℝ) + 1) * (f (j + 2) - 2 * f (j + 1) + f j)) =
      (n : ℝ) * (f (n + 1) - f n) - f n + f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

theorem crowd_discrete_peano (n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (n + 1), crowdPeanoWeight n j * (f (j + 2) - 2 * f (j + 1) + f j)) =
      ((n : ℝ) + 3) / 2 * (f 0 + f (n + 2)) - ∑ j ∈ Finset.range (n + 3), f j := by
  induction n with
  | zero =>
    norm_num [crowdPeanoWeight, Finset.sum_range_succ]
    ring
  | succ n ih =>
    have hstep :
        (∑ j ∈ Finset.range (n + 1), crowdPeanoWeight (n + 1) j * (f (j + 2) - 2 * f (j + 1) + f j)) =
          (∑ j ∈ Finset.range (n + 1), crowdPeanoWeight n j * (f (j + 2) - 2 * f (j + 1) + f j)) +
          (∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) * (f (j + 2) - 2 * f (j + 1) + f j)) / 2 := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [crowdPeanoWeight, Nat.cast_add, Nat.cast_one]
      ring
    rw [Finset.sum_range_succ _ (n + 1), hstep, ih, crowd_peano_first_moment,
      Finset.sum_range_succ f (n + 3)]
    simp only [crowdPeanoWeight, Nat.cast_add, Nat.cast_one]
    ring

example (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (0 + 1), crowdPeanoWeight 0 j * (f (j+2) - 2*f (j+1) + f j)) =
      ((0 : ℝ) + 3) / 2 * (f 0 + f (0 + 2)) - ∑ j ∈ Finset.range (0 + 3), f j :=
  crowd_discrete_peano 0 f
/- @end_donor -/

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-trapezoidal-peano-error-n38-curv3` — Numerical Analysis · Peano Quadrature Kernels):
    Discrete Trapezoidal Peano Kernel Error Constant on 38 Panels (Curvature M₂ = 3).
    Exact discrete trapezoidal Peano constant M₂·N(N²−1)/12 = 27417/2 across 38 panels, strictly improving midpoint-cap rectangle bound M₂·N²(N−1)/8 = 40071/2. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ f : ℕ → ℝ,
    f 0 = 0 → f 38 = 0 →
    (∀ j ∈ Finset.range 37, |f (j + 2) - 2 * f (j + 1) + f j| ≤ (3 : ℝ)) →
    |∑ j ∈ Finset.range 39, f j| ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (27417/2) := by
  refine ⟨by norm_num, ?_⟩
  intro f h0 hN hc
  have hid := crowd_discrete_peano 36 f
  norm_num only [h0, hN, add_zero, mul_zero, zero_sub] at hid
  calc
    |∑ j ∈ Finset.range 39, f j| =
        |∑ j ∈ Finset.range 37, crowdPeanoWeight 36 j * (f (j+2) - 2*f (j+1) + f j)| := by
      rw [hid, abs_neg]
    _ ≤ ∑ j ∈ Finset.range 37, |crowdPeanoWeight 36 j * (f (j+2) - 2*f (j+1) + f j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range 37, crowdPeanoWeight 36 j * (3 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjr : (j : ℝ) < 37 := by exact_mod_cast Finset.mem_range.mp hj
      have hw : 0 ≤ crowdPeanoWeight 36 j := by
        unfold crowdPeanoWeight
        have hcast : ((36 : ℕ) : ℝ) + 1 = (37 : ℝ) := by norm_num
        rw [hcast]
        exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hjr.le)) (by norm_num)
      rw [abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (hc j hj) hw
    _ = 27417/2 := by norm_num [crowdPeanoWeight, Finset.sum_range_succ]

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (27417/2 : ℝ) ≤ C := by
  let f : ℕ → ℝ := fun j => (3 : ℝ) * (j : ℝ) * (38 - (j : ℝ)) / 2
  have hb := h.2 f (by norm_num [f]) (by norm_num [f]) (by
    intro j _
    have hd : f (j+2) - 2*f (j+1) + f j = -(3 : ℝ) := by
      simp only [f, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      ring
    rw [hd]
    norm_num)
  have hs : (∑ j ∈ Finset.range 39, f j) = 27417/2 := by norm_num [f, Finset.sum_range_succ]
  rw [hs] at hb
  norm_num at hb
  exact hb

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
