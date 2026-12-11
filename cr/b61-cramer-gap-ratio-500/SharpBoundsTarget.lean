import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace SharpBounds

/-- Cramér prime gap ratio on the first `50` primes (`p_n ≥ 7`): `(p_{n+1} - p_n) / (log p_n)^2 ≤ C` (`C = 1.1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 3 ≤ n → n < 50 →
    let pn : ℝ := (Nat.nth Nat.Prime n : ℝ)
    let qn : ℝ := (Nat.nth Nat.Prime (n + 1) : ℝ)
    (qn - pn) / (Real.log pn) ^ 2 ≤ C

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

private theorem count_at_31 : Nat.count Nat.Prime 131 = 31 := by
  have h := Nat.count_add Nat.Prime 127 4
  rw [count_at_30,
    show Nat.count (fun k => Nat.Prime (127+k)) 4 = 1 by decide] at h
  exact h

private theorem prime_at_31 : Nat.nth Nat.Prime 31 = 131 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 131)
  rwa [count_at_31] at h

private theorem count_at_32 : Nat.count Nat.Prime 137 = 32 := by
  have h := Nat.count_add Nat.Prime 131 6
  rw [count_at_31,
    show Nat.count (fun k => Nat.Prime (131+k)) 6 = 1 by decide] at h
  exact h

private theorem prime_at_32 : Nat.nth Nat.Prime 32 = 137 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 137)
  rwa [count_at_32] at h

private theorem count_at_33 : Nat.count Nat.Prime 139 = 33 := by
  have h := Nat.count_add Nat.Prime 137 2
  rw [count_at_32,
    show Nat.count (fun k => Nat.Prime (137+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_33 : Nat.nth Nat.Prime 33 = 139 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 139)
  rwa [count_at_33] at h

private theorem count_at_34 : Nat.count Nat.Prime 149 = 34 := by
  have h := Nat.count_add Nat.Prime 139 10
  rw [count_at_33,
    show Nat.count (fun k => Nat.Prime (139+k)) 10 = 1 by decide] at h
  exact h

private theorem prime_at_34 : Nat.nth Nat.Prime 34 = 149 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 149)
  rwa [count_at_34] at h

set_option maxRecDepth 2400 in
private theorem count_at_35 : Nat.count Nat.Prime 151 = 35 := by
  have h := Nat.count_add Nat.Prime 149 2
  rw [count_at_34,
    show Nat.count (fun k => Nat.Prime (149+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_35 : Nat.nth Nat.Prime 35 = 151 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 151)
  rwa [count_at_35] at h

set_option maxRecDepth 2400 in
private theorem count_at_36 : Nat.count Nat.Prime 157 = 36 := by
  have h := Nat.count_add Nat.Prime 151 6
  rw [count_at_35,
    show Nat.count (fun k => Nat.Prime (151+k)) 6 = 1 by decide] at h
  exact h

private theorem prime_at_36 : Nat.nth Nat.Prime 36 = 157 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 157)
  rwa [count_at_36] at h

set_option maxRecDepth 2400 in
private theorem count_at_37 : Nat.count Nat.Prime 163 = 37 := by
  have h := Nat.count_add Nat.Prime 157 6
  rw [count_at_36,
    show Nat.count (fun k => Nat.Prime (157+k)) 6 = 1 by decide] at h
  exact h

private theorem prime_at_37 : Nat.nth Nat.Prime 37 = 163 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 163)
  rwa [count_at_37] at h

set_option maxRecDepth 2400 in
private theorem count_at_38 : Nat.count Nat.Prime 167 = 38 := by
  have h := Nat.count_add Nat.Prime 163 4
  rw [count_at_37,
    show Nat.count (fun k => Nat.Prime (163+k)) 4 = 1 by decide] at h
  exact h

private theorem prime_at_38 : Nat.nth Nat.Prime 38 = 167 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 167)
  rwa [count_at_38] at h

set_option maxRecDepth 2400 in
private theorem count_at_39 : Nat.count Nat.Prime 173 = 39 := by
  have h := Nat.count_add Nat.Prime 167 6
  rw [count_at_38,
    show Nat.count (fun k => Nat.Prime (167+k)) 6 = 1 by decide] at h
  exact h

private theorem prime_at_39 : Nat.nth Nat.Prime 39 = 173 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 173)
  rwa [count_at_39] at h

set_option maxRecDepth 2400 in
private theorem count_at_40 : Nat.count Nat.Prime 179 = 40 := by
  have h := Nat.count_add Nat.Prime 173 6
  rw [count_at_39,
    show Nat.count (fun k => Nat.Prime (173+k)) 6 = 1 by decide] at h
  exact h

private theorem prime_at_40 : Nat.nth Nat.Prime 40 = 179 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 179)
  rwa [count_at_40] at h

set_option maxRecDepth 2400 in
private theorem count_at_41 : Nat.count Nat.Prime 181 = 41 := by
  have h := Nat.count_add Nat.Prime 179 2
  rw [count_at_40,
    show Nat.count (fun k => Nat.Prime (179+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_41 : Nat.nth Nat.Prime 41 = 181 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 181)
  rwa [count_at_41] at h

set_option maxRecDepth 2400 in
private theorem count_at_42 : Nat.count Nat.Prime 191 = 42 := by
  have h := Nat.count_add Nat.Prime 181 10
  rw [count_at_41,
    show Nat.count (fun k => Nat.Prime (181+k)) 10 = 1 by decide] at h
  exact h

private theorem prime_at_42 : Nat.nth Nat.Prime 42 = 191 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 191)
  rwa [count_at_42] at h

set_option maxRecDepth 2400 in
private theorem count_at_43 : Nat.count Nat.Prime 193 = 43 := by
  have h := Nat.count_add Nat.Prime 191 2
  rw [count_at_42,
    show Nat.count (fun k => Nat.Prime (191+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_43 : Nat.nth Nat.Prime 43 = 193 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 193)
  rwa [count_at_43] at h

set_option maxRecDepth 2400 in
private theorem count_at_44 : Nat.count Nat.Prime 197 = 44 := by
  have h := Nat.count_add Nat.Prime 193 4
  rw [count_at_43,
    show Nat.count (fun k => Nat.Prime (193+k)) 4 = 1 by decide] at h
  exact h

private theorem prime_at_44 : Nat.nth Nat.Prime 44 = 197 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 197)
  rwa [count_at_44] at h

set_option maxRecDepth 2400 in
private theorem count_at_45 : Nat.count Nat.Prime 199 = 45 := by
  have h := Nat.count_add Nat.Prime 197 2
  rw [count_at_44,
    show Nat.count (fun k => Nat.Prime (197+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_45 : Nat.nth Nat.Prime 45 = 199 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 199)
  rwa [count_at_45] at h

set_option maxRecDepth 2400 in
private theorem count_at_46 : Nat.count Nat.Prime 211 = 46 := by
  have h := Nat.count_add Nat.Prime 199 12
  rw [count_at_45,
    show Nat.count (fun k => Nat.Prime (199+k)) 12 = 1 by decide] at h
  exact h

private theorem prime_at_46 : Nat.nth Nat.Prime 46 = 211 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 211)
  rwa [count_at_46] at h

set_option maxRecDepth 2400 in
private theorem count_at_47 : Nat.count Nat.Prime 223 = 47 := by
  have h := Nat.count_add Nat.Prime 211 12
  rw [count_at_46,
    show Nat.count (fun k => Nat.Prime (211+k)) 12 = 1 by decide] at h
  exact h

private theorem prime_at_47 : Nat.nth Nat.Prime 47 = 223 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 223)
  rwa [count_at_47] at h

set_option maxRecDepth 2400 in
private theorem count_at_48 : Nat.count Nat.Prime 227 = 48 := by
  have h := Nat.count_add Nat.Prime 223 4
  rw [count_at_47,
    show Nat.count (fun k => Nat.Prime (223+k)) 4 = 1 by decide] at h
  exact h

private theorem prime_at_48 : Nat.nth Nat.Prime 48 = 227 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 227)
  rwa [count_at_48] at h

set_option maxRecDepth 2400 in
private theorem count_at_49 : Nat.count Nat.Prime 229 = 49 := by
  have h := Nat.count_add Nat.Prime 227 2
  rw [count_at_48,
    show Nat.count (fun k => Nat.Prime (227+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_49 : Nat.nth Nat.Prime 49 = 229 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 229)
  rwa [count_at_49] at h

set_option maxRecDepth 2400 in
private theorem count_at_50 : Nat.count Nat.Prime 233 = 50 := by
  have h := Nat.count_add Nat.Prime 229 4
  rw [count_at_49,
    show Nat.count (fun k => Nat.Prime (229+k)) 4 = 1 by decide] at h
  exact h

private theorem prime_at_50 : Nat.nth Nat.Prime 50 = 233 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 233)
  rwa [count_at_50] at h

private theorem logTwoLower : (6931471805599:ℝ)/10^13 ≤ Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1:ℝ)/3) (by norm_num) (by norm_num) 13
  rw [show (1+(1:ℝ)/3)/(1-(1:ℝ)/3) = 2 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

private theorem gap_bound (p q : ℕ) (a : ℝ) (ha : 0 < a)
    (hlog : a ≤ Real.log (p:ℝ)) (h : (q:ℝ)-(p:ℝ) ≤ (105636603/100000000:ℝ)*a^2) :
    ((q:ℝ)-(p:ℝ))/(Real.log (p:ℝ))^2 ≤ 105636603/100000000 :=
  (div_le_iff₀ (pow_pos (ha.trans_le hlog) 2)).mpr
    (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hlog 2) (by norm_num)))

set_option maxHeartbeats 2400000 in
theorem target_bound : target_pred (105636603/100000000) := by
  refine ⟨by norm_num,?_⟩
  intro n hn hmax
  dsimp only
  interval_cases n

  · rw [prime_at_3,prime_at_4]
    have h := Real.sum_range_le_log_div (x := (3/11:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(3/11:ℝ))/(1-(3/11:ℝ)) = (7/4:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (1945910149/1000000000:ℝ) ≤ Real.log (7:ℕ) := by
      rw [show ((7:ℕ):ℝ) = 2^2*(7/4:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 7 11 (1945910149/1000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_4,prime_at_5]
    have h := Real.sum_range_le_log_div (x := (3/19:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(3/19:ℝ))/(1-(3/19:ℝ)) = (11/8:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (23978952727/10000000000:ℝ) ≤ Real.log (11:ℕ) := by
      rw [show ((11:ℕ):ℝ) = 2^3*(11/8:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 11 13 (23978952727/10000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_5,prime_at_6]
    have h := Real.sum_range_le_log_div (x := (5/21:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(5/21:ℝ))/(1-(5/21:ℝ)) = (13/8:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (12824746787/5000000000:ℝ) ≤ Real.log (13:ℕ) := by
      rw [show ((13:ℕ):ℝ) = 2^3*(13/8:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 13 17 (12824746787/5000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_6,prime_at_7]
    have h := Real.sum_range_le_log_div (x := (1/33:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(1/33:ℝ))/(1-(1/33:ℝ)) = (17/16:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (88537917/31250000:ℝ) ≤ Real.log (17:ℕ) := by
      rw [show ((17:ℕ):ℝ) = 2^4*(17/16:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 17 19 (88537917/31250000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_7,prime_at_8]
    have h := Real.sum_range_le_log_div (x := (3/35:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(3/35:ℝ))/(1-(3/35:ℝ)) = (19/16:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (29444389791/10000000000:ℝ) ≤ Real.log (19:ℕ) := by
      rw [show ((19:ℕ):ℝ) = 2^4*(19/16:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 19 23 (29444389791/10000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_8,prime_at_9]
    have h := Real.sum_range_le_log_div (x := (7/39:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(7/39:ℝ))/(1-(7/39:ℝ)) = (23/16:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (31354942159/10000000000:ℝ) ≤ Real.log (23:ℕ) := by
      rw [show ((23:ℕ):ℝ) = 2^4*(23/16:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 23 29 (31354942159/10000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_9,prime_at_10]
    have h := Real.sum_range_le_log_div (x := (13/45:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(13/45:ℝ))/(1-(13/45:ℝ)) = (29/16:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (33672958299/10000000000:ℝ) ≤ Real.log (29:ℕ) := by
      rw [show ((29:ℕ):ℝ) = 2^4*(29/16:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 29 31 (33672958299/10000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_10,prime_at_11]
    have h := Real.sum_range_le_log_div (x := (15/47:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(15/47:ℝ))/(1-(15/47:ℝ)) = (31/16:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (8584968011/2500000000:ℝ) ≤ Real.log (31:ℕ) := by
      rw [show ((31:ℕ):ℝ) = 2^4*(31/16:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 31 37 (8584968011/2500000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_11,prime_at_12]
    have h := Real.sum_range_le_log_div (x := (5/69:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(5/69:ℝ))/(1-(5/69:ℝ)) = (37/32:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (18054589563/5000000000:ℝ) ≤ Real.log (37:ℕ) := by
      rw [show ((37:ℕ):ℝ) = 2^5*(37/32:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 37 41 (18054589563/5000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_12,prime_at_13]
    have h := Real.sum_range_le_log_div (x := (9/73:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(9/73:ℝ))/(1-(9/73:ℝ)) = (41/32:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (37135720667/10000000000:ℝ) ≤ Real.log (41:ℕ) := by
      rw [show ((41:ℕ):ℝ) = 2^5*(41/32:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 41 43 (37135720667/10000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_13,prime_at_14]
    have h := Real.sum_range_le_log_div (x := (11/75:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(11/75:ℝ))/(1-(11/75:ℝ)) = (43/32:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (9403000289/2500000000:ℝ) ≤ Real.log (43:ℕ) := by
      rw [show ((43:ℕ):ℝ) = 2^5*(43/32:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 43 47 (9403000289/2500000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_14,prime_at_15]
    have h := Real.sum_range_le_log_div (x := (15/79:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(15/79:ℝ))/(1-(15/79:ℝ)) = (47/32:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (38501476017/10000000000:ℝ) ≤ Real.log (47:ℕ) := by
      rw [show ((47:ℕ):ℝ) = 2^5*(47/32:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 47 53 (38501476017/10000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_15,prime_at_16]
    have h := Real.sum_range_le_log_div (x := (21/85:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(21/85:ℝ))/(1-(21/85:ℝ)) = (53/32:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (7940583827/2000000000:ℝ) ≤ Real.log (53:ℕ) := by
      rw [show ((53:ℕ):ℝ) = 2^5*(53/32:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 53 59 (7940583827/2000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_16,prime_at_17]
    have h := Real.sum_range_le_log_div (x := (27/91:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(27/91:ℝ))/(1-(27/91:ℝ)) = (59/32:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (40775374439/10000000000:ℝ) ≤ Real.log (59:ℕ) := by
      rw [show ((59:ℕ):ℝ) = 2^5*(59/32:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 59 61 (40775374439/10000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_17,prime_at_18]
    have h := Real.sum_range_le_log_div (x := (29/93:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(29/93:ℝ))/(1-(29/93:ℝ)) = (61/32:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (41108738641/10000000000:ℝ) ≤ Real.log (61:ℕ) := by
      rw [show ((61:ℕ):ℝ) = 2^5*(61/32:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 61 67 (41108738641/10000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_18,prime_at_19]
    have h := Real.sum_range_le_log_div (x := (3/131:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(3/131:ℝ))/(1-(3/131:ℝ)) = (67/64:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (42046926193/10000000000:ℝ) ≤ Real.log (67:ℕ) := by
      rw [show ((67:ℕ):ℝ) = 2^6*(67/64:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 67 71 (42046926193/10000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_19,prime_at_20]
    have h := Real.sum_range_le_log_div (x := (7/135:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(7/135:ℝ))/(1-(7/135:ℝ)) = (71/64:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (4262679877/1000000000:ℝ) ≤ Real.log (71:ℕ) := by
      rw [show ((71:ℕ):ℝ) = 2^6*(71/64:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 71 73 (4262679877/1000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_20,prime_at_21]
    have h := Real.sum_range_le_log_div (x := (9/137:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(9/137:ℝ))/(1-(9/137:ℝ)) = (73/64:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (42904594411/10000000000:ℝ) ≤ Real.log (73:ℕ) := by
      rw [show ((73:ℕ):ℝ) = 2^6*(73/64:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 73 79 (42904594411/10000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_21,prime_at_22]
    have h := Real.sum_range_le_log_div (x := (15/143:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(15/143:ℝ))/(1-(15/143:ℝ)) = (79/64:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (10923619631/2500000000:ℝ) ≤ Real.log (79:ℕ) := by
      rw [show ((79:ℕ):ℝ) = 2^6*(79/64:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 79 83 (10923619631/2500000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_22,prime_at_23]
    have h := Real.sum_range_le_log_div (x := (19/147:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(19/147:ℝ))/(1-(19/147:ℝ)) = (83/64:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (44188406077/10000000000:ℝ) ≤ Real.log (83:ℕ) := by
      rw [show ((83:ℕ):ℝ) = 2^6*(83/64:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 83 89 (44188406077/10000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_23,prime_at_24]
    have h := Real.sum_range_le_log_div (x := (25/153:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(25/153:ℝ))/(1-(25/153:ℝ)) = (89/64:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (44886363697/10000000000:ℝ) ≤ Real.log (89:ℕ) := by
      rw [show ((89:ℕ):ℝ) = 2^6*(89/64:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 89 97 (44886363697/10000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_24,prime_at_25]
    have h := Real.sum_range_le_log_div (x := (33/161:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(33/161:ℝ))/(1-(33/161:ℝ)) = (97/64:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (9149421957/2000000000:ℝ) ≤ Real.log (97:ℕ) := by
      rw [show ((97:ℕ):ℝ) = 2^6*(97/64:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 97 101 (9149421957/2000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_25,prime_at_26]
    have h := Real.sum_range_le_log_div (x := (37/165:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(37/165:ℝ))/(1-(37/165:ℝ)) = (101/64:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (2884450323/625000000:ℝ) ≤ Real.log (101:ℕ) := by
      rw [show ((101:ℕ):ℝ) = 2^6*(101/64:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 101 103 (2884450323/625000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_26,prime_at_27]
    have h := Real.sum_range_le_log_div (x := (39/167:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(39/167:ℝ))/(1-(39/167:ℝ)) = (103/64:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (23173644941/5000000000:ℝ) ≤ Real.log (103:ℕ) := by
      rw [show ((103:ℕ):ℝ) = 2^6*(103/64:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 103 107 (23173644941/5000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_27,prime_at_28]
    have h := Real.sum_range_le_log_div (x := (43/171:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(43/171:ℝ))/(1-(43/171:ℝ)) = (107/64:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (5841036043/1250000000:ℝ) ≤ Real.log (107:ℕ) := by
      rw [show ((107:ℕ):ℝ) = 2^6*(107/64:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 107 109 (5841036043/1250000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_28,prime_at_29]
    have h := Real.sum_range_le_log_div (x := (45/173:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(45/173:ℝ))/(1-(45/173:ℝ)) = (109/64:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (23456739411/5000000000:ℝ) ≤ Real.log (109:ℕ) := by
      rw [show ((109:ℕ):ℝ) = 2^6*(109/64:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 109 113 (23456739411/5000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_29,prime_at_30]
    have h := Real.sum_range_le_log_div (x := (49/177:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(49/177:ℝ))/(1-(49/177:ℝ)) = (113/64:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (47273878187/10000000000:ℝ) ≤ Real.log (113:ℕ) := by
      rw [show ((113:ℕ):ℝ) = 2^6*(113/64:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 113 127 (47273878187/10000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_30,prime_at_31]
    have h := Real.sum_range_le_log_div (x := (63/191:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(63/191:ℝ))/(1-(63/191:ℝ)) = (127/64:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (3027616929/625000000:ℝ) ≤ Real.log (127:ℕ) := by
      rw [show ((127:ℕ):ℝ) = 2^6*(127/64:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 127 131 (3027616929/625000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_31,prime_at_32]
    have h := Real.sum_range_le_log_div (x := (3/259:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(3/259:ℝ))/(1-(3/259:ℝ)) = (131/128:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (3046998327/625000000:ℝ) ≤ Real.log (131:ℕ) := by
      rw [show ((131:ℕ):ℝ) = 2^7*(131/128:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 131 137 (3046998327/625000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_32,prime_at_33]
    have h := Real.sum_range_le_log_div (x := (9/265:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(9/265:ℝ))/(1-(9/265:ℝ)) = (137/128:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (24599904629/5000000000:ℝ) ≤ Real.log (137:ℕ) := by
      rw [show ((137:ℕ):ℝ) = 2^7*(137/128:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 137 139 (24599904629/5000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_33,prime_at_34]
    have h := Real.sum_range_le_log_div (x := (11/267:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(11/267:ℝ))/(1-(11/267:ℝ)) = (139/128:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (49344739331/10000000000:ℝ) ≤ Real.log (139:ℕ) := by
      rw [show ((139:ℕ):ℝ) = 2^7*(139/128:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 139 149 (49344739331/10000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_34,prime_at_35]
    have h := Real.sum_range_le_log_div (x := (21/277:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(21/277:ℝ))/(1-(21/277:ℝ)) = (149/128:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (50039463059/10000000000:ℝ) ≤ Real.log (149:ℕ) := by
      rw [show ((149:ℕ):ℝ) = 2^7*(149/128:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 149 151 (50039463059/10000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_35,prime_at_36]
    have h := Real.sum_range_le_log_div (x := (23/279:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(23/279:ℝ))/(1-(23/279:ℝ)) = (151/128:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (1567899949/312500000:ℝ) ≤ Real.log (151:ℕ) := by
      rw [show ((151:ℕ):ℝ) = 2^7*(151/128:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 151 157 (1567899949/312500000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_36,prime_at_37]
    have h := Real.sum_range_le_log_div (x := (29/285:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(29/285:ℝ))/(1-(29/285:ℝ)) = (157/128:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (50562458053/10000000000:ℝ) ≤ Real.log (157:ℕ) := by
      rw [show ((157:ℕ):ℝ) = 2^7*(157/128:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 157 163 (50562458053/10000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_37,prime_at_38]
    have h := Real.sum_range_le_log_div (x := (35/291:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(35/291:ℝ))/(1-(35/291:ℝ)) = (163/128:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (6367187751/1250000000:ℝ) ≤ Real.log (163:ℕ) := by
      rw [show ((163:ℕ):ℝ) = 2^7*(163/128:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 163 167 (6367187751/1250000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_38,prime_at_39]
    have h := Real.sum_range_le_log_div (x := (39/295:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(39/295:ℝ))/(1-(39/295:ℝ)) = (167/128:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (12794984531/2500000000:ℝ) ≤ Real.log (167:ℕ) := by
      rw [show ((167:ℕ):ℝ) = 2^7*(167/128:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 167 173 (12794984531/2500000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_39,prime_at_40]
    have h := Real.sum_range_le_log_div (x := (45/301:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(45/301:ℝ))/(1-(45/301:ℝ)) = (173/128:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (6441614493/1250000000:ℝ) ≤ Real.log (173:ℕ) := by
      rw [show ((173:ℕ):ℝ) = 2^7*(173/128:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 173 179 (6441614493/1250000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_40,prime_at_41]
    have h := Real.sum_range_le_log_div (x := (51/307:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(51/307:ℝ))/(1-(51/307:ℝ)) = (179/128:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (25936929029/5000000000:ℝ) ≤ Real.log (179:ℕ) := by
      rw [show ((179:ℕ):ℝ) = 2^7*(179/128:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 179 181 (25936929029/5000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_41,prime_at_42]
    have h := Real.sum_range_le_log_div (x := (53/309:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(53/309:ℝ))/(1-(53/309:ℝ)) = (181/128:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (6498121289/1250000000:ℝ) ≤ Real.log (181:ℕ) := by
      rw [show ((181:ℕ):ℝ) = 2^7*(181/128:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 181 191 (6498121289/1250000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_42,prime_at_43]
    have h := Real.sum_range_le_log_div (x := (63/319:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(63/319:ℝ))/(1-(63/319:ℝ)) = (191/128:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (1313068357/250000000:ℝ) ≤ Real.log (191:ℕ) := by
      rw [show ((191:ℕ):ℝ) = 2^7*(191/128:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 191 193 (1313068357/250000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_43,prime_at_44]
    have h := Real.sum_range_le_log_div (x := (65/321:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(65/321:ℝ))/(1-(65/321:ℝ)) = (193/128:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (52626901889/10000000000:ℝ) ≤ Real.log (193:ℕ) := by
      rw [show ((193:ℕ):ℝ) = 2^7*(193/128:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 193 197 (52626901889/10000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_44,prime_at_45]
    have h := Real.sum_range_le_log_div (x := (69/325:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(69/325:ℝ))/(1-(69/325:ℝ)) = (197/128:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (52832037287/10000000000:ℝ) ≤ Real.log (197:ℕ) := by
      rw [show ((197:ℕ):ℝ) = 2^7*(197/128:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 197 199 (52832037287/10000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_45,prime_at_46]
    have h := Real.sum_range_le_log_div (x := (71/327:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(71/327:ℝ))/(1-(71/327:ℝ)) = (199/128:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (52933048247/10000000000:ℝ) ≤ Real.log (199:ℕ) := by
      rw [show ((199:ℕ):ℝ) = 2^7*(199/128:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 199 211 (52933048247/10000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_46,prime_at_47]
    have h := Real.sum_range_le_log_div (x := (83/339:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(83/339:ℝ))/(1-(83/339:ℝ)) = (211/128:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (26759290667/5000000000:ℝ) ≤ Real.log (211:ℕ) := by
      rw [show ((211:ℕ):ℝ) = 2^7*(211/128:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 211 223 (26759290667/5000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_47,prime_at_48]
    have h := Real.sum_range_le_log_div (x := (95/351:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(95/351:ℝ))/(1-(95/351:ℝ)) = (223/128:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (27035858857/5000000000:ℝ) ≤ Real.log (223:ℕ) := by
      rw [show ((223:ℕ):ℝ) = 2^7*(223/128:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 223 227 (27035858857/5000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_48,prime_at_49]
    have h := Real.sum_range_le_log_div (x := (99/355:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(99/355:ℝ))/(1-(99/355:ℝ)) = (227/128:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (27124750087/5000000000:ℝ) ≤ Real.log (227:ℕ) := by
      rw [show ((227:ℕ):ℝ) = 2^7*(227/128:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 227 229 (27124750087/5000000000:ℝ) (by norm_num) hlow (by norm_num)

  · rw [prime_at_49,prime_at_50]
    have h := Real.sum_range_le_log_div (x := (101/357:ℝ)) (by norm_num) (by norm_num) 13
    rw [show (1+(101/357:ℝ))/(1-(101/357:ℝ)) = (229/128:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hlow : (10867444007/2000000000:ℝ) ≤ Real.log (229:ℕ) := by
      rw [show ((229:ℕ):ℝ) = 2^7*(229/128:ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      linarith only [logTwoLower,h]
    exact gap_bound 229 233 (10867444007/2000000000:ℝ) (by norm_num) hlow (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
