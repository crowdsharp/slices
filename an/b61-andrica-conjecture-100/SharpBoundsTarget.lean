/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under an/b61-andrica-conjecture-100/ (exclude .lake/) -/

import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.Real.Sqrt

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

section PrimeCountTable
set_option maxRecDepth 2400

private theorem count_at_35 : Nat.count Nat.Prime 151 = 35 := by
  have h := Nat.count_add Nat.Prime 149 2
  rw [count_at_34,
    show Nat.count (fun k => Nat.Prime (149+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_35 : Nat.nth Nat.Prime 35 = 151 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 151)
  rwa [count_at_35] at h

private theorem count_at_36 : Nat.count Nat.Prime 157 = 36 := by
  have h := Nat.count_add Nat.Prime 151 6
  rw [count_at_35,
    show Nat.count (fun k => Nat.Prime (151+k)) 6 = 1 by decide] at h
  exact h

private theorem prime_at_36 : Nat.nth Nat.Prime 36 = 157 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 157)
  rwa [count_at_36] at h

private theorem count_at_37 : Nat.count Nat.Prime 163 = 37 := by
  have h := Nat.count_add Nat.Prime 157 6
  rw [count_at_36,
    show Nat.count (fun k => Nat.Prime (157+k)) 6 = 1 by decide] at h
  exact h

private theorem prime_at_37 : Nat.nth Nat.Prime 37 = 163 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 163)
  rwa [count_at_37] at h

private theorem count_at_38 : Nat.count Nat.Prime 167 = 38 := by
  have h := Nat.count_add Nat.Prime 163 4
  rw [count_at_37,
    show Nat.count (fun k => Nat.Prime (163+k)) 4 = 1 by decide] at h
  exact h

private theorem prime_at_38 : Nat.nth Nat.Prime 38 = 167 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 167)
  rwa [count_at_38] at h

private theorem count_at_39 : Nat.count Nat.Prime 173 = 39 := by
  have h := Nat.count_add Nat.Prime 167 6
  rw [count_at_38,
    show Nat.count (fun k => Nat.Prime (167+k)) 6 = 1 by decide] at h
  exact h

private theorem prime_at_39 : Nat.nth Nat.Prime 39 = 173 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 173)
  rwa [count_at_39] at h

private theorem count_at_40 : Nat.count Nat.Prime 179 = 40 := by
  have h := Nat.count_add Nat.Prime 173 6
  rw [count_at_39,
    show Nat.count (fun k => Nat.Prime (173+k)) 6 = 1 by decide] at h
  exact h

private theorem prime_at_40 : Nat.nth Nat.Prime 40 = 179 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 179)
  rwa [count_at_40] at h

private theorem count_at_41 : Nat.count Nat.Prime 181 = 41 := by
  have h := Nat.count_add Nat.Prime 179 2
  rw [count_at_40,
    show Nat.count (fun k => Nat.Prime (179+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_41 : Nat.nth Nat.Prime 41 = 181 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 181)
  rwa [count_at_41] at h

private theorem count_at_42 : Nat.count Nat.Prime 191 = 42 := by
  have h := Nat.count_add Nat.Prime 181 10
  rw [count_at_41,
    show Nat.count (fun k => Nat.Prime (181+k)) 10 = 1 by decide] at h
  exact h

private theorem prime_at_42 : Nat.nth Nat.Prime 42 = 191 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 191)
  rwa [count_at_42] at h

private theorem count_at_43 : Nat.count Nat.Prime 193 = 43 := by
  have h := Nat.count_add Nat.Prime 191 2
  rw [count_at_42,
    show Nat.count (fun k => Nat.Prime (191+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_43 : Nat.nth Nat.Prime 43 = 193 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 193)
  rwa [count_at_43] at h

private theorem count_at_44 : Nat.count Nat.Prime 197 = 44 := by
  have h := Nat.count_add Nat.Prime 193 4
  rw [count_at_43,
    show Nat.count (fun k => Nat.Prime (193+k)) 4 = 1 by decide] at h
  exact h

private theorem prime_at_44 : Nat.nth Nat.Prime 44 = 197 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 197)
  rwa [count_at_44] at h

private theorem count_at_45 : Nat.count Nat.Prime 199 = 45 := by
  have h := Nat.count_add Nat.Prime 197 2
  rw [count_at_44,
    show Nat.count (fun k => Nat.Prime (197+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_45 : Nat.nth Nat.Prime 45 = 199 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 199)
  rwa [count_at_45] at h

private theorem count_at_46 : Nat.count Nat.Prime 211 = 46 := by
  have h := Nat.count_add Nat.Prime 199 12
  rw [count_at_45,
    show Nat.count (fun k => Nat.Prime (199+k)) 12 = 1 by decide] at h
  exact h

private theorem prime_at_46 : Nat.nth Nat.Prime 46 = 211 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 211)
  rwa [count_at_46] at h

private theorem count_at_47 : Nat.count Nat.Prime 223 = 47 := by
  have h := Nat.count_add Nat.Prime 211 12
  rw [count_at_46,
    show Nat.count (fun k => Nat.Prime (211+k)) 12 = 1 by decide] at h
  exact h

private theorem prime_at_47 : Nat.nth Nat.Prime 47 = 223 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 223)
  rwa [count_at_47] at h

private theorem count_at_48 : Nat.count Nat.Prime 227 = 48 := by
  have h := Nat.count_add Nat.Prime 223 4
  rw [count_at_47,
    show Nat.count (fun k => Nat.Prime (223+k)) 4 = 1 by decide] at h
  exact h

private theorem prime_at_48 : Nat.nth Nat.Prime 48 = 227 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 227)
  rwa [count_at_48] at h

private theorem count_at_49 : Nat.count Nat.Prime 229 = 49 := by
  have h := Nat.count_add Nat.Prime 227 2
  rw [count_at_48,
    show Nat.count (fun k => Nat.Prime (227+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_49 : Nat.nth Nat.Prime 49 = 229 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 229)
  rwa [count_at_49] at h

private theorem count_at_50 : Nat.count Nat.Prime 233 = 50 := by
  have h := Nat.count_add Nat.Prime 229 4
  rw [count_at_49,
    show Nat.count (fun k => Nat.Prime (229+k)) 4 = 1 by decide] at h
  exact h

private theorem prime_at_50 : Nat.nth Nat.Prime 50 = 233 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 233)
  rwa [count_at_50] at h

end PrimeCountTable

end SharpBounds

namespace SharpBounds

/-- Andrica's conjecture on the first `50` primes: `√p_{n+1} - √p_n ≤ C` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, n < 50 →
    Real.sqrt (Nat.nth Nat.Prime (n + 1) : ℝ) - Real.sqrt (Nat.nth Nat.Prime n : ℝ) ≤ C

theorem target_bound : target_pred (670873479290809258613317/1000000000000000000000000) := by
  refine ⟨by norm_num,?_⟩
  intro n hn
  interval_cases n

  · rw [prime_at_0,prime_at_1]
    have hlow : (1414213562373:ℝ)/1000000000000 ≤ Real.sqrt (2:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (3:ℕ) ≤ (1732050807569:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_1,prime_at_2]
    have hlow : (1732050807568:ℝ)/1000000000000 ≤ Real.sqrt (3:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (5:ℕ) ≤ (2236067977500:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_2,prime_at_3]
    have hlow : (2236067977499:ℝ)/1000000000000 ≤ Real.sqrt (5:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (7:ℕ) ≤ (2645751311065:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_3,prime_at_4]
    have hlow : (26457513110645905905016157536:ℝ)/10000000000000000000000000000 ≤ Real.sqrt (7:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (11:ℕ) ≤ (33166247903553998491149327367:ℝ)/10000000000000000000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_4,prime_at_5]
    have hlow : (3316624790355:ℝ)/1000000000000 ≤ Real.sqrt (11:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (13:ℕ) ≤ (3605551275464:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_5,prime_at_6]
    have hlow : (3605551275463:ℝ)/1000000000000 ≤ Real.sqrt (13:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (17:ℕ) ≤ (4123105625618:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_6,prime_at_7]
    have hlow : (4123105625617:ℝ)/1000000000000 ≤ Real.sqrt (17:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (19:ℕ) ≤ (4358898943541:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_7,prime_at_8]
    have hlow : (4358898943540:ℝ)/1000000000000 ≤ Real.sqrt (19:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (23:ℕ) ≤ (4795831523313:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_8,prime_at_9]
    have hlow : (4795831523312:ℝ)/1000000000000 ≤ Real.sqrt (23:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (29:ℕ) ≤ (5385164807135:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_9,prime_at_10]
    have hlow : (5385164807134:ℝ)/1000000000000 ≤ Real.sqrt (29:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (31:ℕ) ≤ (5567764362831:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_10,prime_at_11]
    have hlow : (5567764362830:ℝ)/1000000000000 ≤ Real.sqrt (31:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (37:ℕ) ≤ (6082762530299:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_11,prime_at_12]
    have hlow : (6082762530298:ℝ)/1000000000000 ≤ Real.sqrt (37:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (41:ℕ) ≤ (6403124237433:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_12,prime_at_13]
    have hlow : (6403124237432:ℝ)/1000000000000 ≤ Real.sqrt (41:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (43:ℕ) ≤ (6557438524303:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_13,prime_at_14]
    have hlow : (6557438524302:ℝ)/1000000000000 ≤ Real.sqrt (43:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (47:ℕ) ≤ (6855654600402:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_14,prime_at_15]
    have hlow : (6855654600401:ℝ)/1000000000000 ≤ Real.sqrt (47:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (53:ℕ) ≤ (7280109889281:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_15,prime_at_16]
    have hlow : (7280109889280:ℝ)/1000000000000 ≤ Real.sqrt (53:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (59:ℕ) ≤ (7681145747869:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_16,prime_at_17]
    have hlow : (7681145747868:ℝ)/1000000000000 ≤ Real.sqrt (59:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (61:ℕ) ≤ (7810249675907:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_17,prime_at_18]
    have hlow : (7810249675906:ℝ)/1000000000000 ≤ Real.sqrt (61:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (67:ℕ) ≤ (8185352771873:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_18,prime_at_19]
    have hlow : (8185352771872:ℝ)/1000000000000 ≤ Real.sqrt (67:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (71:ℕ) ≤ (8426149773177:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_19,prime_at_20]
    have hlow : (8426149773176:ℝ)/1000000000000 ≤ Real.sqrt (71:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (73:ℕ) ≤ (8544003745318:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_20,prime_at_21]
    have hlow : (8544003745317:ℝ)/1000000000000 ≤ Real.sqrt (73:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (79:ℕ) ≤ (8888194417316:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_21,prime_at_22]
    have hlow : (8888194417315:ℝ)/1000000000000 ≤ Real.sqrt (79:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (83:ℕ) ≤ (9110433579145:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_22,prime_at_23]
    have hlow : (9110433579144:ℝ)/1000000000000 ≤ Real.sqrt (83:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (89:ℕ) ≤ (9433981132057:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_23,prime_at_24]
    have hlow : (9433981132056:ℝ)/1000000000000 ≤ Real.sqrt (89:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (97:ℕ) ≤ (9848857801797:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_24,prime_at_25]
    have hlow : (9848857801796:ℝ)/1000000000000 ≤ Real.sqrt (97:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (101:ℕ) ≤ (10049875621121:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_25,prime_at_26]
    have hlow : (10049875621120:ℝ)/1000000000000 ≤ Real.sqrt (101:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (103:ℕ) ≤ (10148891565093:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_26,prime_at_27]
    have hlow : (10148891565092:ℝ)/1000000000000 ≤ Real.sqrt (103:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (107:ℕ) ≤ (10344080432789:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_27,prime_at_28]
    have hlow : (10344080432788:ℝ)/1000000000000 ≤ Real.sqrt (107:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (109:ℕ) ≤ (10440306508911:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_28,prime_at_29]
    have hlow : (10440306508910:ℝ)/1000000000000 ≤ Real.sqrt (109:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (113:ℕ) ≤ (10630145812735:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_29,prime_at_30]
    have hlow : (10630145812734:ℝ)/1000000000000 ≤ Real.sqrt (113:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (127:ℕ) ≤ (11269427669585:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_30,prime_at_31]
    have hlow : (11269427669584:ℝ)/1000000000000 ≤ Real.sqrt (127:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (131:ℕ) ≤ (11445523142260:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_31,prime_at_32]
    have hlow : (11445523142259:ℝ)/1000000000000 ≤ Real.sqrt (131:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (137:ℕ) ≤ (11704699910720:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_32,prime_at_33]
    have hlow : (11704699910719:ℝ)/1000000000000 ≤ Real.sqrt (137:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (139:ℕ) ≤ (11789826122552:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_33,prime_at_34]
    have hlow : (11789826122551:ℝ)/1000000000000 ≤ Real.sqrt (139:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (149:ℕ) ≤ (12206555615734:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_34,prime_at_35]
    have hlow : (12206555615733:ℝ)/1000000000000 ≤ Real.sqrt (149:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (151:ℕ) ≤ (12288205727445:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_35,prime_at_36]
    have hlow : (12288205727444:ℝ)/1000000000000 ≤ Real.sqrt (151:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (157:ℕ) ≤ (12529964086142:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_36,prime_at_37]
    have hlow : (12529964086141:ℝ)/1000000000000 ≤ Real.sqrt (157:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (163:ℕ) ≤ (12767145334804:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_37,prime_at_38]
    have hlow : (12767145334803:ℝ)/1000000000000 ≤ Real.sqrt (163:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (167:ℕ) ≤ (12922847983321:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_38,prime_at_39]
    have hlow : (12922847983320:ℝ)/1000000000000 ≤ Real.sqrt (167:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (173:ℕ) ≤ (13152946437966:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_39,prime_at_40]
    have hlow : (13152946437965:ℝ)/1000000000000 ≤ Real.sqrt (173:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (179:ℕ) ≤ (13379088160260:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_40,prime_at_41]
    have hlow : (13379088160259:ℝ)/1000000000000 ≤ Real.sqrt (179:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (181:ℕ) ≤ (13453624047074:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_41,prime_at_42]
    have hlow : (13453624047073:ℝ)/1000000000000 ≤ Real.sqrt (181:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (191:ℕ) ≤ (13820274961086:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_42,prime_at_43]
    have hlow : (13820274961085:ℝ)/1000000000000 ≤ Real.sqrt (191:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (193:ℕ) ≤ (13892443989450:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_43,prime_at_44]
    have hlow : (13892443989449:ℝ)/1000000000000 ≤ Real.sqrt (193:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (197:ℕ) ≤ (14035668847619:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_44,prime_at_45]
    have hlow : (14035668847618:ℝ)/1000000000000 ≤ Real.sqrt (197:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (199:ℕ) ≤ (14106735979666:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_45,prime_at_46]
    have hlow : (14106735979665:ℝ)/1000000000000 ≤ Real.sqrt (199:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (211:ℕ) ≤ (14525839046334:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_46,prime_at_47]
    have hlow : (14525839046333:ℝ)/1000000000000 ≤ Real.sqrt (211:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (223:ℕ) ≤ (14933184523069:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_47,prime_at_48]
    have hlow : (14933184523068:ℝ)/1000000000000 ≤ Real.sqrt (223:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (227:ℕ) ≤ (15066519173320:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_48,prime_at_49]
    have hlow : (15066519173319:ℝ)/1000000000000 ≤ Real.sqrt (227:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (229:ℕ) ≤ (15132745950422:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

  · rw [prime_at_49,prime_at_50]
    have hlow : (15132745950421:ℝ)/1000000000000 ≤ Real.sqrt (229:ℕ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt (233:ℕ) ≤ (15264337522474:ℝ)/1000000000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [hlow,hhigh]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
