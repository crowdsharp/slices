import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Bonse's inequality for `4 ≤ n ≤ 12`: `(p_{n+1})^2 ≤ C * ∏_{k<n} p_k` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 4 ≤ n → n ≤ 12 →
    ((Nat.nth Nat.Prime n : ℝ) ^ 2) ≤ C * (∏ k ∈ Finset.range n, (Nat.nth Nat.Prime k : ℝ))

end SharpBounds

namespace SharpBounds
private theorem count_start : Nat.count Nat.Prime 2 = 0 := by decide

private theorem prime_at_0 : Nat.nth Nat.Prime 0 = 2 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 2)
  rwa [count_start] at h

private theorem count_at_1 : Nat.count Nat.Prime 3 = 1 := by
  have h := Nat.count_add Nat.Prime 2 1
  rw [count_start,
    show Nat.count (fun k => Nat.Prime (2+k)) 1 = 1 by decide] at h
  exact h

private theorem prime_at_1 : Nat.nth Nat.Prime 1 = 3 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 3)
  rwa [count_at_1] at h

private theorem count_at_2 : Nat.count Nat.Prime 5 = 2 := by
  have h := Nat.count_add Nat.Prime 3 2
  rw [count_at_1,
    show Nat.count (fun k => Nat.Prime (3+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_2 : Nat.nth Nat.Prime 2 = 5 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 5)
  rwa [count_at_2] at h

private theorem count_at_3 : Nat.count Nat.Prime 7 = 3 := by
  have h := Nat.count_add Nat.Prime 5 2
  rw [count_at_2,
    show Nat.count (fun k => Nat.Prime (5+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_3 : Nat.nth Nat.Prime 3 = 7 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 7)
  rwa [count_at_3] at h

private theorem count_at_4 : Nat.count Nat.Prime 11 = 4 := by
  have h := Nat.count_add Nat.Prime 7 4
  rw [count_at_3,
    show Nat.count (fun k => Nat.Prime (7+k)) 4 = 1 by decide] at h
  exact h

private theorem prime_at_4 : Nat.nth Nat.Prime 4 = 11 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 11)
  rwa [count_at_4] at h

private theorem count_at_5 : Nat.count Nat.Prime 13 = 5 := by
  have h := Nat.count_add Nat.Prime 11 2
  rw [count_at_4,
    show Nat.count (fun k => Nat.Prime (11+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_5 : Nat.nth Nat.Prime 5 = 13 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 13)
  rwa [count_at_5] at h

private theorem count_at_6 : Nat.count Nat.Prime 17 = 6 := by
  have h := Nat.count_add Nat.Prime 13 4
  rw [count_at_5,
    show Nat.count (fun k => Nat.Prime (13+k)) 4 = 1 by decide] at h
  exact h

private theorem prime_at_6 : Nat.nth Nat.Prime 6 = 17 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 17)
  rwa [count_at_6] at h

private theorem count_at_7 : Nat.count Nat.Prime 19 = 7 := by
  have h := Nat.count_add Nat.Prime 17 2
  rw [count_at_6,
    show Nat.count (fun k => Nat.Prime (17+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_7 : Nat.nth Nat.Prime 7 = 19 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 19)
  rwa [count_at_7] at h

private theorem count_at_8 : Nat.count Nat.Prime 23 = 8 := by
  have h := Nat.count_add Nat.Prime 19 4
  rw [count_at_7,
    show Nat.count (fun k => Nat.Prime (19+k)) 4 = 1 by decide] at h
  exact h

private theorem prime_at_8 : Nat.nth Nat.Prime 8 = 23 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 23)
  rwa [count_at_8] at h

private theorem count_at_9 : Nat.count Nat.Prime 29 = 9 := by
  have h := Nat.count_add Nat.Prime 23 6
  rw [count_at_8,
    show Nat.count (fun k => Nat.Prime (23+k)) 6 = 1 by decide] at h
  exact h

private theorem prime_at_9 : Nat.nth Nat.Prime 9 = 29 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 29)
  rwa [count_at_9] at h

private theorem count_at_10 : Nat.count Nat.Prime 31 = 10 := by
  have h := Nat.count_add Nat.Prime 29 2
  rw [count_at_9,
    show Nat.count (fun k => Nat.Prime (29+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_10 : Nat.nth Nat.Prime 10 = 31 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 31)
  rwa [count_at_10] at h

private theorem count_at_11 : Nat.count Nat.Prime 37 = 11 := by
  have h := Nat.count_add Nat.Prime 31 6
  rw [count_at_10,
    show Nat.count (fun k => Nat.Prime (31+k)) 6 = 1 by decide] at h
  exact h

private theorem prime_at_11 : Nat.nth Nat.Prime 11 = 37 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 37)
  rwa [count_at_11] at h

private theorem count_at_12 : Nat.count Nat.Prime 41 = 12 := by
  have h := Nat.count_add Nat.Prime 37 4
  rw [count_at_11,
    show Nat.count (fun k => Nat.Prime (37+k)) 4 = 1 by decide] at h
  exact h

private theorem prime_at_12 : Nat.nth Nat.Prime 12 = 41 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 41)
  rwa [count_at_12] at h

theorem target_bound : target_pred (121/210) := by
  refine ⟨by norm_num,?_⟩
  intro n hn hmax
  interval_cases n
  · rw [prime_at_4, ← Nat.cast_prod]
    have h : (∏ k ∈ Finset.range 4, Nat.nth Nat.Prime k) = 210 := by
      norm_num [Finset.prod_range_succ, prime_at_0, prime_at_1, prime_at_2, prime_at_3]
    rw [h]
    norm_num
  · rw [prime_at_5, ← Nat.cast_prod]
    have h : (∏ k ∈ Finset.range 5, Nat.nth Nat.Prime k) = 2310 := by
      norm_num [Finset.prod_range_succ, prime_at_0, prime_at_1, prime_at_2, prime_at_3, prime_at_4]
    rw [h]
    norm_num
  · rw [prime_at_6, ← Nat.cast_prod]
    have h : (∏ k ∈ Finset.range 6, Nat.nth Nat.Prime k) = 30030 := by
      norm_num [Finset.prod_range_succ, prime_at_0, prime_at_1, prime_at_2, prime_at_3, prime_at_4, prime_at_5]
    rw [h]
    norm_num
  · rw [prime_at_7, ← Nat.cast_prod]
    have h : (∏ k ∈ Finset.range 7, Nat.nth Nat.Prime k) = 510510 := by
      norm_num [Finset.prod_range_succ, prime_at_0, prime_at_1, prime_at_2, prime_at_3, prime_at_4, prime_at_5, prime_at_6]
    rw [h]
    norm_num
  · rw [prime_at_8, ← Nat.cast_prod]
    have h : (∏ k ∈ Finset.range 8, Nat.nth Nat.Prime k) = 9699690 := by
      norm_num [Finset.prod_range_succ, prime_at_0, prime_at_1, prime_at_2, prime_at_3, prime_at_4, prime_at_5, prime_at_6, prime_at_7]
    rw [h]
    norm_num
  · rw [prime_at_9, ← Nat.cast_prod]
    have h : (∏ k ∈ Finset.range 9, Nat.nth Nat.Prime k) = 223092870 := by
      norm_num [Finset.prod_range_succ, prime_at_0, prime_at_1, prime_at_2, prime_at_3, prime_at_4, prime_at_5, prime_at_6, prime_at_7, prime_at_8]
    rw [h]
    norm_num
  · rw [prime_at_10, ← Nat.cast_prod]
    have h : (∏ k ∈ Finset.range 10, Nat.nth Nat.Prime k) = 6469693230 := by
      norm_num [Finset.prod_range_succ, prime_at_0, prime_at_1, prime_at_2, prime_at_3, prime_at_4, prime_at_5, prime_at_6, prime_at_7, prime_at_8, prime_at_9]
    rw [h]
    norm_num
  · rw [prime_at_11, ← Nat.cast_prod]
    have h : (∏ k ∈ Finset.range 11, Nat.nth Nat.Prime k) = 200560490130 := by
      norm_num [Finset.prod_range_succ, prime_at_0, prime_at_1, prime_at_2, prime_at_3, prime_at_4, prime_at_5, prime_at_6, prime_at_7, prime_at_8, prime_at_9, prime_at_10]
    rw [h]
    norm_num
  · rw [prime_at_12, ← Nat.cast_prod]
    have h : (∏ k ∈ Finset.range 12, Nat.nth Nat.Prime k) = 7420738134810 := by
      norm_num [Finset.prod_range_succ, prime_at_0, prime_at_1, prime_at_2, prime_at_3, prime_at_4, prime_at_5, prime_at_6, prime_at_7, prime_at_8, prime_at_9, prime_at_10, prime_at_11]
    rw [h]
    norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
