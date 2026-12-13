import GaussCircleDag.Specs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

namespace GaussCircleDag.SmallRadiusGaussCircleShard30

open Specs

private def countBelow (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countBelow f n + f n

private theorem countBelow_eq (f : ℕ → ℕ) (n : ℕ) :
    countBelow f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [countBelow]
  | succ n ih => rw [countBelow, Finset.sum_range_succ, ih]

private def count (r : ℕ) : ℕ :=
  countBelow (fun i => countBelow (fun j =>
    if ((i : ℤ) + -(r : ℤ)) ^ 2 + ((j : ℤ) + -(r : ℤ)) ^ 2 ≤ (r : ℤ) ^ 2 then 1 else 0)
    (2 * r + 1)) (2 * r + 1)

private theorem circle_eq_count (r : ℕ) : circleLatticeCount r = count r := by
  rw [circleLatticeCount, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  simp only [Int.Icc_eq_finset_map, Finset.sum_map,
    Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  have hs : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
  rw [hs]
  simp only [count, countBelow_eq, add_comm]

private theorem bound_of_interval (r c : ℕ) (l : ℝ)
    (hl : 0 ≤ l) (hlr : l ^ 2 ≤ r)
    (hlo : (c : ℝ) - 3.141592 * (r : ℝ) ^ 2 ≤ 4 * l)
    (hhi : 3.141593 * (r : ℝ) ^ 2 - (c : ℝ) ≤ 4 * l) :
    |(c : ℝ) - Real.pi * (r : ℝ) ^ 2| ≤ 4 * ((r : ℝ) ^ (1 / 2 : ℝ)) := by
  rw [← Real.sqrt_eq_rpow]
  have hs := (Real.le_sqrt hl (by positivity)).mpr hlr
  have hlpi := mul_le_mul_of_nonneg_right Real.pi_gt_d6.le (sq_nonneg (r : ℝ))
  have hhpi := mul_le_mul_of_nonneg_right Real.pi_lt_d6.le (sq_nonneg (r : ℝ))
  rw [abs_le]
  constructor <;> linarith only [hs, hlpi, hhpi, hlo, hhi]

set_option maxRecDepth 4000 in
theorem small_radius_gauss_30_ok : SmallRadiusGaussCircleShard30Spec := by
  intro r hr h30
  rw [circle_eq_count]
  interval_cases r
  · have hc : count 1 = 5 := rfl
    rw [hc]
    exact bound_of_interval 1 5 (100 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 2 = 13 := rfl
    rw [hc]
    exact bound_of_interval 2 13 (141 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 3 = 29 := rfl
    rw [hc]
    exact bound_of_interval 3 29 (173 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 4 = 49 := rfl
    rw [hc]
    exact bound_of_interval 4 49 (200 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 5 = 81 := rfl
    rw [hc]
    exact bound_of_interval 5 81 (223 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 6 = 113 := rfl
    rw [hc]
    exact bound_of_interval 6 113 (244 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 7 = 149 := rfl
    rw [hc]
    exact bound_of_interval 7 149 (264 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 8 = 197 := rfl
    rw [hc]
    exact bound_of_interval 8 197 (282 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 9 = 253 := rfl
    rw [hc]
    exact bound_of_interval 9 253 (300 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 10 = 317 := rfl
    rw [hc]
    exact bound_of_interval 10 317 (316 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 11 = 377 := rfl
    rw [hc]
    exact bound_of_interval 11 377 (331 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 12 = 441 := rfl
    rw [hc]
    exact bound_of_interval 12 441 (346 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 13 = 529 := rfl
    rw [hc]
    exact bound_of_interval 13 529 (360 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 14 = 613 := rfl
    rw [hc]
    exact bound_of_interval 14 613 (374 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 15 = 709 := rfl
    rw [hc]
    exact bound_of_interval 15 709 (387 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 16 = 797 := rfl
    rw [hc]
    exact bound_of_interval 16 797 (400 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 17 = 901 := rfl
    rw [hc]
    exact bound_of_interval 17 901 (412 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 18 = 1009 := rfl
    rw [hc]
    exact bound_of_interval 18 1009 (424 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 19 = 1129 := rfl
    rw [hc]
    exact bound_of_interval 19 1129 (435 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 20 = 1257 := rfl
    rw [hc]
    exact bound_of_interval 20 1257 (447 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 21 = 1373 := rfl
    rw [hc]
    exact bound_of_interval 21 1373 (458 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 22 = 1517 := rfl
    rw [hc]
    exact bound_of_interval 22 1517 (469 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 23 = 1653 := rfl
    rw [hc]
    exact bound_of_interval 23 1653 (479 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 24 = 1793 := rfl
    rw [hc]
    exact bound_of_interval 24 1793 (489 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 25 = 1961 := rfl
    rw [hc]
    exact bound_of_interval 25 1961 (500 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 26 = 2121 := rfl
    rw [hc]
    exact bound_of_interval 26 2121 (509 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 27 = 2289 := rfl
    rw [hc]
    exact bound_of_interval 27 2289 (519 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 28 = 2453 := rfl
    rw [hc]
    exact bound_of_interval 28 2453 (529 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 29 = 2629 := rfl
    rw [hc]
    exact bound_of_interval 29 2629 (538 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hc : count 30 = 2821 := rfl
    rw [hc]
    exact bound_of_interval 30 2821 (547 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#print axioms small_radius_gauss_30_ok

end GaussCircleDag.SmallRadiusGaussCircleShard30
