/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fi/b61-firoozbakht-conjecture-50/ (exclude .lake/) -/

import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.SpecialFunctions.Pow.Real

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

private theorem count_at_13 : Nat.count Nat.Prime 43 = 13 := by
  have h := Nat.count_add Nat.Prime 41 2
  rw [count_at_12,
    show Nat.count (fun k => Nat.Prime (41+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_13 : Nat.nth Nat.Prime 13 = 43 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 43)
  rwa [count_at_13] at h

private theorem count_at_14 : Nat.count Nat.Prime 47 = 14 := by
  have h := Nat.count_add Nat.Prime 43 4
  rw [count_at_13,
    show Nat.count (fun k => Nat.Prime (43+k)) 4 = 1 by decide] at h
  exact h

private theorem prime_at_14 : Nat.nth Nat.Prime 14 = 47 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 47)
  rwa [count_at_14] at h

private theorem count_at_15 : Nat.count Nat.Prime 53 = 15 := by
  have h := Nat.count_add Nat.Prime 47 6
  rw [count_at_14,
    show Nat.count (fun k => Nat.Prime (47+k)) 6 = 1 by decide] at h
  exact h

private theorem prime_at_15 : Nat.nth Nat.Prime 15 = 53 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 53)
  rwa [count_at_15] at h

private theorem count_at_16 : Nat.count Nat.Prime 59 = 16 := by
  have h := Nat.count_add Nat.Prime 53 6
  rw [count_at_15,
    show Nat.count (fun k => Nat.Prime (53+k)) 6 = 1 by decide] at h
  exact h

private theorem prime_at_16 : Nat.nth Nat.Prime 16 = 59 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 59)
  rwa [count_at_16] at h

private theorem count_at_17 : Nat.count Nat.Prime 61 = 17 := by
  have h := Nat.count_add Nat.Prime 59 2
  rw [count_at_16,
    show Nat.count (fun k => Nat.Prime (59+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_17 : Nat.nth Nat.Prime 17 = 61 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 61)
  rwa [count_at_17] at h

private theorem count_at_18 : Nat.count Nat.Prime 67 = 18 := by
  have h := Nat.count_add Nat.Prime 61 6
  rw [count_at_17,
    show Nat.count (fun k => Nat.Prime (61+k)) 6 = 1 by decide] at h
  exact h

private theorem prime_at_18 : Nat.nth Nat.Prime 18 = 67 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 67)
  rwa [count_at_18] at h

private theorem count_at_19 : Nat.count Nat.Prime 71 = 19 := by
  have h := Nat.count_add Nat.Prime 67 4
  rw [count_at_18,
    show Nat.count (fun k => Nat.Prime (67+k)) 4 = 1 by decide] at h
  exact h

private theorem prime_at_19 : Nat.nth Nat.Prime 19 = 71 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 71)
  rwa [count_at_19] at h

private theorem count_at_20 : Nat.count Nat.Prime 73 = 20 := by
  have h := Nat.count_add Nat.Prime 71 2
  rw [count_at_19,
    show Nat.count (fun k => Nat.Prime (71+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_20 : Nat.nth Nat.Prime 20 = 73 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 73)
  rwa [count_at_20] at h

private theorem count_at_21 : Nat.count Nat.Prime 79 = 21 := by
  have h := Nat.count_add Nat.Prime 73 6
  rw [count_at_20,
    show Nat.count (fun k => Nat.Prime (73+k)) 6 = 1 by decide] at h
  exact h

private theorem prime_at_21 : Nat.nth Nat.Prime 21 = 79 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 79)
  rwa [count_at_21] at h

private theorem count_at_22 : Nat.count Nat.Prime 83 = 22 := by
  have h := Nat.count_add Nat.Prime 79 4
  rw [count_at_21,
    show Nat.count (fun k => Nat.Prime (79+k)) 4 = 1 by decide] at h
  exact h

private theorem prime_at_22 : Nat.nth Nat.Prime 22 = 83 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 83)
  rwa [count_at_22] at h

private theorem count_at_23 : Nat.count Nat.Prime 89 = 23 := by
  have h := Nat.count_add Nat.Prime 83 6
  rw [count_at_22,
    show Nat.count (fun k => Nat.Prime (83+k)) 6 = 1 by decide] at h
  exact h

private theorem prime_at_23 : Nat.nth Nat.Prime 23 = 89 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 89)
  rwa [count_at_23] at h

private theorem count_at_24 : Nat.count Nat.Prime 97 = 24 := by
  have h := Nat.count_add Nat.Prime 89 8
  rw [count_at_23,
    show Nat.count (fun k => Nat.Prime (89+k)) 8 = 1 by decide] at h
  exact h

private theorem prime_at_24 : Nat.nth Nat.Prime 24 = 97 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 97)
  rwa [count_at_24] at h

private theorem count_at_25 : Nat.count Nat.Prime 101 = 25 := by
  have h := Nat.count_add Nat.Prime 97 4
  rw [count_at_24,
    show Nat.count (fun k => Nat.Prime (97+k)) 4 = 1 by decide] at h
  exact h

private theorem prime_at_25 : Nat.nth Nat.Prime 25 = 101 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 101)
  rwa [count_at_25] at h

private theorem count_at_26 : Nat.count Nat.Prime 103 = 26 := by
  have h := Nat.count_add Nat.Prime 101 2
  rw [count_at_25,
    show Nat.count (fun k => Nat.Prime (101+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_26 : Nat.nth Nat.Prime 26 = 103 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 103)
  rwa [count_at_26] at h

private theorem count_at_27 : Nat.count Nat.Prime 107 = 27 := by
  have h := Nat.count_add Nat.Prime 103 4
  rw [count_at_26,
    show Nat.count (fun k => Nat.Prime (103+k)) 4 = 1 by decide] at h
  exact h

private theorem prime_at_27 : Nat.nth Nat.Prime 27 = 107 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 107)
  rwa [count_at_27] at h

private theorem count_at_28 : Nat.count Nat.Prime 109 = 28 := by
  have h := Nat.count_add Nat.Prime 107 2
  rw [count_at_27,
    show Nat.count (fun k => Nat.Prime (107+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_28 : Nat.nth Nat.Prime 28 = 109 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 109)
  rwa [count_at_28] at h

private theorem count_at_29 : Nat.count Nat.Prime 113 = 29 := by
  have h := Nat.count_add Nat.Prime 109 4
  rw [count_at_28,
    show Nat.count (fun k => Nat.Prime (109+k)) 4 = 1 by decide] at h
  exact h

private theorem prime_at_29 : Nat.nth Nat.Prime 29 = 113 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 113)
  rwa [count_at_29] at h

private theorem count_at_30 : Nat.count Nat.Prime 127 = 30 := by
  have h := Nat.count_add Nat.Prime 113 14
  rw [count_at_29,
    show Nat.count (fun k => Nat.Prime (113+k)) 14 = 1 by decide] at h
  exact h

private theorem prime_at_30 : Nat.nth Nat.Prime 30 = 127 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 127)
  rwa [count_at_30] at h

private theorem rational_power_check {p q a b : ℕ}
    (h : q^a*1000000000000000^(a*b) ≤ 998685370489562^(a*b)*p^b) :
    (q:ℝ)^a ≤ (998685370489562/1000000000000000:ℝ)^(a*b)*(p:ℝ)^b := by
  rw [div_pow, div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast h

private theorem root_bound (p q a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (q:ℝ)^a ≤ (998685370489562/1000000000000000:ℝ)^(a*b)*(p:ℝ)^b) :
    (q:ℝ) ^ ((1:ℝ)/(b:ℝ)) ≤ (998685370489562/1000000000000000:ℝ)*(p:ℝ)^((1:ℝ)/(a:ℝ)) := by
  have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have ha_mul : (1/(a:ℝ))*((a*b:ℕ):ℝ) = b := by push_cast; field_simp
  have hb_mul : (1/(b:ℝ))*((a*b:ℕ):ℝ) = a := by push_cast; field_simp
  apply le_of_pow_le_pow_left₀ (Nat.mul_ne_zero ha hb) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg q), hb_mul, Real.rpow_natCast,
    ← Real.rpow_mul_natCast (Nat.cast_nonneg p), ha_mul, Real.rpow_natCast]
  exact h

end SharpBounds

namespace SharpBounds

/-- Firoozbakht's conjecture on the first `30` primes: `p_{n+1}^(1/(n+2)) ≤ C * p_n^(1/(n+1))` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, n < 30 →
    ((Nat.nth Nat.Prime (n + 1) : ℝ) ^ ((1 : ℝ) / ((n + 2 : ℕ) : ℝ))) ≤
      C * ((Nat.nth Nat.Prime n : ℝ) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem target_bound : target_pred (998685370489562/1000000000000000) := by
  refine ⟨by norm_num,?_⟩
  intro n hn
  interval_cases n

  · rw [prime_at_0,prime_at_1]
    exact root_bound 2 3 1 2 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_1,prime_at_2]
    exact root_bound 3 5 2 3 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_2,prime_at_3]
    exact root_bound 5 7 3 4 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_3,prime_at_4]
    exact root_bound 7 11 4 5 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_4,prime_at_5]
    exact root_bound 11 13 5 6 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_5,prime_at_6]
    exact root_bound 13 17 6 7 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_6,prime_at_7]
    exact root_bound 17 19 7 8 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_7,prime_at_8]
    exact root_bound 19 23 8 9 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_8,prime_at_9]
    exact root_bound 23 29 9 10 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_9,prime_at_10]
    exact root_bound 29 31 10 11 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_10,prime_at_11]
    exact root_bound 31 37 11 12 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_11,prime_at_12]
    exact root_bound 37 41 12 13 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_12,prime_at_13]
    exact root_bound 41 43 13 14 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_13,prime_at_14]
    exact root_bound 43 47 14 15 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_14,prime_at_15]
    exact root_bound 47 53 15 16 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_15,prime_at_16]
    exact root_bound 53 59 16 17 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_16,prime_at_17]
    exact root_bound 59 61 17 18 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_17,prime_at_18]
    exact root_bound 61 67 18 19 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_18,prime_at_19]
    exact root_bound 67 71 19 20 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_19,prime_at_20]
    exact root_bound 71 73 20 21 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_20,prime_at_21]
    exact root_bound 73 79 21 22 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_21,prime_at_22]
    exact root_bound 79 83 22 23 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_22,prime_at_23]
    exact root_bound 83 89 23 24 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_23,prime_at_24]
    exact root_bound 89 97 24 25 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_24,prime_at_25]
    exact root_bound 97 101 25 26 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_25,prime_at_26]
    exact root_bound 101 103 26 27 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_26,prime_at_27]
    exact root_bound 103 107 27 28 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_27,prime_at_28]
    exact root_bound 107 109 28 29 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_28,prime_at_29]
    exact root_bound 109 113 29 30 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

  · rw [prime_at_29,prime_at_30]
    exact root_bound 113 127 30 31 (by decide) (by decide)
      (rational_power_check (by decide +kernel))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
