module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Simproc.Factors

@[expose] public section

private theorem liouville0 : (∑ k ∈ Finset.Icc 1 0, (-1 : ℤ) ^ k.primeFactorsList.length) = 0 := by
  norm_num [show Finset.Icc (1:ℕ) 0 = ∅ by decide]

private theorem liouville1 : (∑ k ∈ Finset.Icc 1 1, (-1 : ℤ) ^ k.primeFactorsList.length) = 1 := by
  rw [show (1:ℕ) = 0+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (0:ℕ)+1), liouville0]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville2 : (∑ k ∈ Finset.Icc 1 2, (-1 : ℤ) ^ k.primeFactorsList.length) = 0 := by
  rw [show (2:ℕ) = 1+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (1:ℕ)+1), liouville1]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville3 : (∑ k ∈ Finset.Icc 1 3, (-1 : ℤ) ^ k.primeFactorsList.length) = -1 := by
  rw [show (3:ℕ) = 2+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (2:ℕ)+1), liouville2]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville4 : (∑ k ∈ Finset.Icc 1 4, (-1 : ℤ) ^ k.primeFactorsList.length) = 0 := by
  rw [show (4:ℕ) = 3+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (3:ℕ)+1), liouville3]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville5 : (∑ k ∈ Finset.Icc 1 5, (-1 : ℤ) ^ k.primeFactorsList.length) = -1 := by
  rw [show (5:ℕ) = 4+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (4:ℕ)+1), liouville4]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville6 : (∑ k ∈ Finset.Icc 1 6, (-1 : ℤ) ^ k.primeFactorsList.length) = 0 := by
  rw [show (6:ℕ) = 5+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (5:ℕ)+1), liouville5]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville7 : (∑ k ∈ Finset.Icc 1 7, (-1 : ℤ) ^ k.primeFactorsList.length) = -1 := by
  rw [show (7:ℕ) = 6+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (6:ℕ)+1), liouville6]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville8 : (∑ k ∈ Finset.Icc 1 8, (-1 : ℤ) ^ k.primeFactorsList.length) = -2 := by
  rw [show (8:ℕ) = 7+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (7:ℕ)+1), liouville7]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville9 : (∑ k ∈ Finset.Icc 1 9, (-1 : ℤ) ^ k.primeFactorsList.length) = -1 := by
  rw [show (9:ℕ) = 8+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (8:ℕ)+1), liouville8]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville10 : (∑ k ∈ Finset.Icc 1 10, (-1 : ℤ) ^ k.primeFactorsList.length) = 0 := by
  rw [show (10:ℕ) = 9+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (9:ℕ)+1), liouville9]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville11 : (∑ k ∈ Finset.Icc 1 11, (-1 : ℤ) ^ k.primeFactorsList.length) = -1 := by
  rw [show (11:ℕ) = 10+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (10:ℕ)+1), liouville10]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville12 : (∑ k ∈ Finset.Icc 1 12, (-1 : ℤ) ^ k.primeFactorsList.length) = -2 := by
  rw [show (12:ℕ) = 11+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (11:ℕ)+1), liouville11]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville13 : (∑ k ∈ Finset.Icc 1 13, (-1 : ℤ) ^ k.primeFactorsList.length) = -3 := by
  rw [show (13:ℕ) = 12+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (12:ℕ)+1), liouville12]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville14 : (∑ k ∈ Finset.Icc 1 14, (-1 : ℤ) ^ k.primeFactorsList.length) = -2 := by
  rw [show (14:ℕ) = 13+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (13:ℕ)+1), liouville13]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville15 : (∑ k ∈ Finset.Icc 1 15, (-1 : ℤ) ^ k.primeFactorsList.length) = -1 := by
  rw [show (15:ℕ) = 14+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (14:ℕ)+1), liouville14]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville16 : (∑ k ∈ Finset.Icc 1 16, (-1 : ℤ) ^ k.primeFactorsList.length) = 0 := by
  rw [show (16:ℕ) = 15+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (15:ℕ)+1), liouville15]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville17 : (∑ k ∈ Finset.Icc 1 17, (-1 : ℤ) ^ k.primeFactorsList.length) = -1 := by
  rw [show (17:ℕ) = 16+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (16:ℕ)+1), liouville16]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville18 : (∑ k ∈ Finset.Icc 1 18, (-1 : ℤ) ^ k.primeFactorsList.length) = -2 := by
  rw [show (18:ℕ) = 17+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (17:ℕ)+1), liouville17]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville19 : (∑ k ∈ Finset.Icc 1 19, (-1 : ℤ) ^ k.primeFactorsList.length) = -3 := by
  rw [show (19:ℕ) = 18+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (18:ℕ)+1), liouville18]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville20 : (∑ k ∈ Finset.Icc 1 20, (-1 : ℤ) ^ k.primeFactorsList.length) = -4 := by
  rw [show (20:ℕ) = 19+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (19:ℕ)+1), liouville19]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville21 : (∑ k ∈ Finset.Icc 1 21, (-1 : ℤ) ^ k.primeFactorsList.length) = -3 := by
  rw [show (21:ℕ) = 20+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (20:ℕ)+1), liouville20]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville22 : (∑ k ∈ Finset.Icc 1 22, (-1 : ℤ) ^ k.primeFactorsList.length) = -2 := by
  rw [show (22:ℕ) = 21+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (21:ℕ)+1), liouville21]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville23 : (∑ k ∈ Finset.Icc 1 23, (-1 : ℤ) ^ k.primeFactorsList.length) = -3 := by
  rw [show (23:ℕ) = 22+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (22:ℕ)+1), liouville22]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville24 : (∑ k ∈ Finset.Icc 1 24, (-1 : ℤ) ^ k.primeFactorsList.length) = -2 := by
  rw [show (24:ℕ) = 23+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (23:ℕ)+1), liouville23]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville25 : (∑ k ∈ Finset.Icc 1 25, (-1 : ℤ) ^ k.primeFactorsList.length) = -1 := by
  rw [show (25:ℕ) = 24+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (24:ℕ)+1), liouville24]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville26 : (∑ k ∈ Finset.Icc 1 26, (-1 : ℤ) ^ k.primeFactorsList.length) = 0 := by
  rw [show (26:ℕ) = 25+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (25:ℕ)+1), liouville25]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville27 : (∑ k ∈ Finset.Icc 1 27, (-1 : ℤ) ^ k.primeFactorsList.length) = -1 := by
  rw [show (27:ℕ) = 26+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (26:ℕ)+1), liouville26]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville28 : (∑ k ∈ Finset.Icc 1 28, (-1 : ℤ) ^ k.primeFactorsList.length) = -2 := by
  rw [show (28:ℕ) = 27+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (27:ℕ)+1), liouville27]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville29 : (∑ k ∈ Finset.Icc 1 29, (-1 : ℤ) ^ k.primeFactorsList.length) = -3 := by
  rw [show (29:ℕ) = 28+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (28:ℕ)+1), liouville28]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville30 : (∑ k ∈ Finset.Icc 1 30, (-1 : ℤ) ^ k.primeFactorsList.length) = -4 := by
  rw [show (30:ℕ) = 29+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (29:ℕ)+1), liouville29]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville31 : (∑ k ∈ Finset.Icc 1 31, (-1 : ℤ) ^ k.primeFactorsList.length) = -5 := by
  rw [show (31:ℕ) = 30+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (30:ℕ)+1), liouville30]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville32 : (∑ k ∈ Finset.Icc 1 32, (-1 : ℤ) ^ k.primeFactorsList.length) = -6 := by
  rw [show (32:ℕ) = 31+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (31:ℕ)+1), liouville31]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville33 : (∑ k ∈ Finset.Icc 1 33, (-1 : ℤ) ^ k.primeFactorsList.length) = -5 := by
  rw [show (33:ℕ) = 32+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (32:ℕ)+1), liouville32]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville34 : (∑ k ∈ Finset.Icc 1 34, (-1 : ℤ) ^ k.primeFactorsList.length) = -4 := by
  rw [show (34:ℕ) = 33+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (33:ℕ)+1), liouville33]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville35 : (∑ k ∈ Finset.Icc 1 35, (-1 : ℤ) ^ k.primeFactorsList.length) = -3 := by
  rw [show (35:ℕ) = 34+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (34:ℕ)+1), liouville34]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville36 : (∑ k ∈ Finset.Icc 1 36, (-1 : ℤ) ^ k.primeFactorsList.length) = -2 := by
  rw [show (36:ℕ) = 35+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (35:ℕ)+1), liouville35]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville37 : (∑ k ∈ Finset.Icc 1 37, (-1 : ℤ) ^ k.primeFactorsList.length) = -3 := by
  rw [show (37:ℕ) = 36+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (36:ℕ)+1), liouville36]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville38 : (∑ k ∈ Finset.Icc 1 38, (-1 : ℤ) ^ k.primeFactorsList.length) = -2 := by
  rw [show (38:ℕ) = 37+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (37:ℕ)+1), liouville37]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville39 : (∑ k ∈ Finset.Icc 1 39, (-1 : ℤ) ^ k.primeFactorsList.length) = -1 := by
  rw [show (39:ℕ) = 38+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (38:ℕ)+1), liouville38]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville40 : (∑ k ∈ Finset.Icc 1 40, (-1 : ℤ) ^ k.primeFactorsList.length) = 0 := by
  rw [show (40:ℕ) = 39+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (39:ℕ)+1), liouville39]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville41 : (∑ k ∈ Finset.Icc 1 41, (-1 : ℤ) ^ k.primeFactorsList.length) = -1 := by
  rw [show (41:ℕ) = 40+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (40:ℕ)+1), liouville40]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville42 : (∑ k ∈ Finset.Icc 1 42, (-1 : ℤ) ^ k.primeFactorsList.length) = -2 := by
  rw [show (42:ℕ) = 41+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (41:ℕ)+1), liouville41]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville43 : (∑ k ∈ Finset.Icc 1 43, (-1 : ℤ) ^ k.primeFactorsList.length) = -3 := by
  rw [show (43:ℕ) = 42+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (42:ℕ)+1), liouville42]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville44 : (∑ k ∈ Finset.Icc 1 44, (-1 : ℤ) ^ k.primeFactorsList.length) = -4 := by
  rw [show (44:ℕ) = 43+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (43:ℕ)+1), liouville43]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville45 : (∑ k ∈ Finset.Icc 1 45, (-1 : ℤ) ^ k.primeFactorsList.length) = -5 := by
  rw [show (45:ℕ) = 44+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (44:ℕ)+1), liouville44]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville46 : (∑ k ∈ Finset.Icc 1 46, (-1 : ℤ) ^ k.primeFactorsList.length) = -4 := by
  rw [show (46:ℕ) = 45+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (45:ℕ)+1), liouville45]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville47 : (∑ k ∈ Finset.Icc 1 47, (-1 : ℤ) ^ k.primeFactorsList.length) = -5 := by
  rw [show (47:ℕ) = 46+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (46:ℕ)+1), liouville46]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville48 : (∑ k ∈ Finset.Icc 1 48, (-1 : ℤ) ^ k.primeFactorsList.length) = -6 := by
  rw [show (48:ℕ) = 47+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (47:ℕ)+1), liouville47]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville49 : (∑ k ∈ Finset.Icc 1 49, (-1 : ℤ) ^ k.primeFactorsList.length) = -5 := by
  rw [show (49:ℕ) = 48+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (48:ℕ)+1), liouville48]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville50 : (∑ k ∈ Finset.Icc 1 50, (-1 : ℤ) ^ k.primeFactorsList.length) = -6 := by
  rw [show (50:ℕ) = 49+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (49:ℕ)+1), liouville49]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville51 : (∑ k ∈ Finset.Icc 1 51, (-1 : ℤ) ^ k.primeFactorsList.length) = -5 := by
  rw [show (51:ℕ) = 50+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (50:ℕ)+1), liouville50]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville52 : (∑ k ∈ Finset.Icc 1 52, (-1 : ℤ) ^ k.primeFactorsList.length) = -6 := by
  rw [show (52:ℕ) = 51+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (51:ℕ)+1), liouville51]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville53 : (∑ k ∈ Finset.Icc 1 53, (-1 : ℤ) ^ k.primeFactorsList.length) = -7 := by
  rw [show (53:ℕ) = 52+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (52:ℕ)+1), liouville52]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville54 : (∑ k ∈ Finset.Icc 1 54, (-1 : ℤ) ^ k.primeFactorsList.length) = -6 := by
  rw [show (54:ℕ) = 53+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (53:ℕ)+1), liouville53]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville55 : (∑ k ∈ Finset.Icc 1 55, (-1 : ℤ) ^ k.primeFactorsList.length) = -5 := by
  rw [show (55:ℕ) = 54+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (54:ℕ)+1), liouville54]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville56 : (∑ k ∈ Finset.Icc 1 56, (-1 : ℤ) ^ k.primeFactorsList.length) = -4 := by
  rw [show (56:ℕ) = 55+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (55:ℕ)+1), liouville55]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville57 : (∑ k ∈ Finset.Icc 1 57, (-1 : ℤ) ^ k.primeFactorsList.length) = -3 := by
  rw [show (57:ℕ) = 56+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (56:ℕ)+1), liouville56]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville58 : (∑ k ∈ Finset.Icc 1 58, (-1 : ℤ) ^ k.primeFactorsList.length) = -2 := by
  rw [show (58:ℕ) = 57+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (57:ℕ)+1), liouville57]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville59 : (∑ k ∈ Finset.Icc 1 59, (-1 : ℤ) ^ k.primeFactorsList.length) = -3 := by
  rw [show (59:ℕ) = 58+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (58:ℕ)+1), liouville58]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville60 : (∑ k ∈ Finset.Icc 1 60, (-1 : ℤ) ^ k.primeFactorsList.length) = -2 := by
  rw [show (60:ℕ) = 59+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (59:ℕ)+1), liouville59]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville61 : (∑ k ∈ Finset.Icc 1 61, (-1 : ℤ) ^ k.primeFactorsList.length) = -3 := by
  rw [show (61:ℕ) = 60+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (60:ℕ)+1), liouville60]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville62 : (∑ k ∈ Finset.Icc 1 62, (-1 : ℤ) ^ k.primeFactorsList.length) = -2 := by
  rw [show (62:ℕ) = 61+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (61:ℕ)+1), liouville61]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville63 : (∑ k ∈ Finset.Icc 1 63, (-1 : ℤ) ^ k.primeFactorsList.length) = -3 := by
  rw [show (63:ℕ) = 62+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (62:ℕ)+1), liouville62]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville64 : (∑ k ∈ Finset.Icc 1 64, (-1 : ℤ) ^ k.primeFactorsList.length) = -2 := by
  rw [show (64:ℕ) = 63+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (63:ℕ)+1), liouville63]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville65 : (∑ k ∈ Finset.Icc 1 65, (-1 : ℤ) ^ k.primeFactorsList.length) = -1 := by
  rw [show (65:ℕ) = 64+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (64:ℕ)+1), liouville64]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville66 : (∑ k ∈ Finset.Icc 1 66, (-1 : ℤ) ^ k.primeFactorsList.length) = -2 := by
  rw [show (66:ℕ) = 65+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (65:ℕ)+1), liouville65]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville67 : (∑ k ∈ Finset.Icc 1 67, (-1 : ℤ) ^ k.primeFactorsList.length) = -3 := by
  rw [show (67:ℕ) = 66+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (66:ℕ)+1), liouville66]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville68 : (∑ k ∈ Finset.Icc 1 68, (-1 : ℤ) ^ k.primeFactorsList.length) = -4 := by
  rw [show (68:ℕ) = 67+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (67:ℕ)+1), liouville67]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville69 : (∑ k ∈ Finset.Icc 1 69, (-1 : ℤ) ^ k.primeFactorsList.length) = -3 := by
  rw [show (69:ℕ) = 68+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (68:ℕ)+1), liouville68]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville70 : (∑ k ∈ Finset.Icc 1 70, (-1 : ℤ) ^ k.primeFactorsList.length) = -4 := by
  rw [show (70:ℕ) = 69+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (69:ℕ)+1), liouville69]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville71 : (∑ k ∈ Finset.Icc 1 71, (-1 : ℤ) ^ k.primeFactorsList.length) = -5 := by
  rw [show (71:ℕ) = 70+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (70:ℕ)+1), liouville70]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville72 : (∑ k ∈ Finset.Icc 1 72, (-1 : ℤ) ^ k.primeFactorsList.length) = -6 := by
  rw [show (72:ℕ) = 71+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (71:ℕ)+1), liouville71]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville73 : (∑ k ∈ Finset.Icc 1 73, (-1 : ℤ) ^ k.primeFactorsList.length) = -7 := by
  rw [show (73:ℕ) = 72+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (72:ℕ)+1), liouville72]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville74 : (∑ k ∈ Finset.Icc 1 74, (-1 : ℤ) ^ k.primeFactorsList.length) = -6 := by
  rw [show (74:ℕ) = 73+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (73:ℕ)+1), liouville73]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville75 : (∑ k ∈ Finset.Icc 1 75, (-1 : ℤ) ^ k.primeFactorsList.length) = -7 := by
  rw [show (75:ℕ) = 74+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (74:ℕ)+1), liouville74]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville76 : (∑ k ∈ Finset.Icc 1 76, (-1 : ℤ) ^ k.primeFactorsList.length) = -8 := by
  rw [show (76:ℕ) = 75+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (75:ℕ)+1), liouville75]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville77 : (∑ k ∈ Finset.Icc 1 77, (-1 : ℤ) ^ k.primeFactorsList.length) = -7 := by
  rw [show (77:ℕ) = 76+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (76:ℕ)+1), liouville76]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville78 : (∑ k ∈ Finset.Icc 1 78, (-1 : ℤ) ^ k.primeFactorsList.length) = -8 := by
  rw [show (78:ℕ) = 77+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (77:ℕ)+1), liouville77]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville79 : (∑ k ∈ Finset.Icc 1 79, (-1 : ℤ) ^ k.primeFactorsList.length) = -9 := by
  rw [show (79:ℕ) = 78+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (78:ℕ)+1), liouville78]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville80 : (∑ k ∈ Finset.Icc 1 80, (-1 : ℤ) ^ k.primeFactorsList.length) = -10 := by
  rw [show (80:ℕ) = 79+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (79:ℕ)+1), liouville79]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville81 : (∑ k ∈ Finset.Icc 1 81, (-1 : ℤ) ^ k.primeFactorsList.length) = -9 := by
  rw [show (81:ℕ) = 80+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (80:ℕ)+1), liouville80]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville82 : (∑ k ∈ Finset.Icc 1 82, (-1 : ℤ) ^ k.primeFactorsList.length) = -8 := by
  rw [show (82:ℕ) = 81+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (81:ℕ)+1), liouville81]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville83 : (∑ k ∈ Finset.Icc 1 83, (-1 : ℤ) ^ k.primeFactorsList.length) = -9 := by
  rw [show (83:ℕ) = 82+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (82:ℕ)+1), liouville82]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville84 : (∑ k ∈ Finset.Icc 1 84, (-1 : ℤ) ^ k.primeFactorsList.length) = -8 := by
  rw [show (84:ℕ) = 83+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (83:ℕ)+1), liouville83]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville85 : (∑ k ∈ Finset.Icc 1 85, (-1 : ℤ) ^ k.primeFactorsList.length) = -7 := by
  rw [show (85:ℕ) = 84+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (84:ℕ)+1), liouville84]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville86 : (∑ k ∈ Finset.Icc 1 86, (-1 : ℤ) ^ k.primeFactorsList.length) = -6 := by
  rw [show (86:ℕ) = 85+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (85:ℕ)+1), liouville85]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville87 : (∑ k ∈ Finset.Icc 1 87, (-1 : ℤ) ^ k.primeFactorsList.length) = -5 := by
  rw [show (87:ℕ) = 86+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (86:ℕ)+1), liouville86]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville88 : (∑ k ∈ Finset.Icc 1 88, (-1 : ℤ) ^ k.primeFactorsList.length) = -4 := by
  rw [show (88:ℕ) = 87+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (87:ℕ)+1), liouville87]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville89 : (∑ k ∈ Finset.Icc 1 89, (-1 : ℤ) ^ k.primeFactorsList.length) = -5 := by
  rw [show (89:ℕ) = 88+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (88:ℕ)+1), liouville88]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville90 : (∑ k ∈ Finset.Icc 1 90, (-1 : ℤ) ^ k.primeFactorsList.length) = -4 := by
  rw [show (90:ℕ) = 89+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (89:ℕ)+1), liouville89]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville91 : (∑ k ∈ Finset.Icc 1 91, (-1 : ℤ) ^ k.primeFactorsList.length) = -3 := by
  rw [show (91:ℕ) = 90+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (90:ℕ)+1), liouville90]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville92 : (∑ k ∈ Finset.Icc 1 92, (-1 : ℤ) ^ k.primeFactorsList.length) = -4 := by
  rw [show (92:ℕ) = 91+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (91:ℕ)+1), liouville91]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville93 : (∑ k ∈ Finset.Icc 1 93, (-1 : ℤ) ^ k.primeFactorsList.length) = -3 := by
  rw [show (93:ℕ) = 92+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (92:ℕ)+1), liouville92]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville94 : (∑ k ∈ Finset.Icc 1 94, (-1 : ℤ) ^ k.primeFactorsList.length) = -2 := by
  rw [show (94:ℕ) = 93+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (93:ℕ)+1), liouville93]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville95 : (∑ k ∈ Finset.Icc 1 95, (-1 : ℤ) ^ k.primeFactorsList.length) = -1 := by
  rw [show (95:ℕ) = 94+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (94:ℕ)+1), liouville94]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville96 : (∑ k ∈ Finset.Icc 1 96, (-1 : ℤ) ^ k.primeFactorsList.length) = 0 := by
  rw [show (96:ℕ) = 95+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (95:ℕ)+1), liouville95]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville97 : (∑ k ∈ Finset.Icc 1 97, (-1 : ℤ) ^ k.primeFactorsList.length) = -1 := by
  rw [show (97:ℕ) = 96+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (96:ℕ)+1), liouville96]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville98 : (∑ k ∈ Finset.Icc 1 98, (-1 : ℤ) ^ k.primeFactorsList.length) = -2 := by
  rw [show (98:ℕ) = 97+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (97:ℕ)+1), liouville97]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville99 : (∑ k ∈ Finset.Icc 1 99, (-1 : ℤ) ^ k.primeFactorsList.length) = -3 := by
  rw [show (99:ℕ) = 98+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (98:ℕ)+1), liouville98]
  norm_num [Nat.primeFactorsList_ofNat]

private theorem liouville100 : (∑ k ∈ Finset.Icc 1 100, (-1 : ℤ) ^ k.primeFactorsList.length) = -2 := by
  rw [show (100:ℕ) = 99+1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ (99:ℕ)+1), liouville99]
  norm_num [Nat.primeFactorsList_ofNat]

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/li/b31-liouville-sum-l-le-100-neg/ (exclude .lake/) -/


namespace SharpBounds

/-- Verified non-positive Pólya prefix `[2, C]` for the Liouville summatory function `L(n) = ∑_{k=1}^n (-1)^{Ω(k)} ≤ 0`. -/
def target_pred (C : ℝ) : Prop :=
  2 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → (n : ℝ) ≤ C →
    (∑ k ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ (k.primeFactorsList.length))) ≤ 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (100) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro n hn hN
  have hi : n ≤ 100 := by exact_mod_cast hN
  interval_cases n
  · rw [liouville2] <;> norm_num
  · rw [liouville3] <;> norm_num
  · rw [liouville4] <;> norm_num
  · rw [liouville5] <;> norm_num
  · rw [liouville6] <;> norm_num
  · rw [liouville7] <;> norm_num
  · rw [liouville8] <;> norm_num
  · rw [liouville9] <;> norm_num
  · rw [liouville10] <;> norm_num
  · rw [liouville11] <;> norm_num
  · rw [liouville12] <;> norm_num
  · rw [liouville13] <;> norm_num
  · rw [liouville14] <;> norm_num
  · rw [liouville15] <;> norm_num
  · rw [liouville16] <;> norm_num
  · rw [liouville17] <;> norm_num
  · rw [liouville18] <;> norm_num
  · rw [liouville19] <;> norm_num
  · rw [liouville20] <;> norm_num
  · rw [liouville21] <;> norm_num
  · rw [liouville22] <;> norm_num
  · rw [liouville23] <;> norm_num
  · rw [liouville24] <;> norm_num
  · rw [liouville25] <;> norm_num
  · rw [liouville26] <;> norm_num
  · rw [liouville27] <;> norm_num
  · rw [liouville28] <;> norm_num
  · rw [liouville29] <;> norm_num
  · rw [liouville30] <;> norm_num
  · rw [liouville31] <;> norm_num
  · rw [liouville32] <;> norm_num
  · rw [liouville33] <;> norm_num
  · rw [liouville34] <;> norm_num
  · rw [liouville35] <;> norm_num
  · rw [liouville36] <;> norm_num
  · rw [liouville37] <;> norm_num
  · rw [liouville38] <;> norm_num
  · rw [liouville39] <;> norm_num
  · rw [liouville40] <;> norm_num
  · rw [liouville41] <;> norm_num
  · rw [liouville42] <;> norm_num
  · rw [liouville43] <;> norm_num
  · rw [liouville44] <;> norm_num
  · rw [liouville45] <;> norm_num
  · rw [liouville46] <;> norm_num
  · rw [liouville47] <;> norm_num
  · rw [liouville48] <;> norm_num
  · rw [liouville49] <;> norm_num
  · rw [liouville50] <;> norm_num
  · rw [liouville51] <;> norm_num
  · rw [liouville52] <;> norm_num
  · rw [liouville53] <;> norm_num
  · rw [liouville54] <;> norm_num
  · rw [liouville55] <;> norm_num
  · rw [liouville56] <;> norm_num
  · rw [liouville57] <;> norm_num
  · rw [liouville58] <;> norm_num
  · rw [liouville59] <;> norm_num
  · rw [liouville60] <;> norm_num
  · rw [liouville61] <;> norm_num
  · rw [liouville62] <;> norm_num
  · rw [liouville63] <;> norm_num
  · rw [liouville64] <;> norm_num
  · rw [liouville65] <;> norm_num
  · rw [liouville66] <;> norm_num
  · rw [liouville67] <;> norm_num
  · rw [liouville68] <;> norm_num
  · rw [liouville69] <;> norm_num
  · rw [liouville70] <;> norm_num
  · rw [liouville71] <;> norm_num
  · rw [liouville72] <;> norm_num
  · rw [liouville73] <;> norm_num
  · rw [liouville74] <;> norm_num
  · rw [liouville75] <;> norm_num
  · rw [liouville76] <;> norm_num
  · rw [liouville77] <;> norm_num
  · rw [liouville78] <;> norm_num
  · rw [liouville79] <;> norm_num
  · rw [liouville80] <;> norm_num
  · rw [liouville81] <;> norm_num
  · rw [liouville82] <;> norm_num
  · rw [liouville83] <;> norm_num
  · rw [liouville84] <;> norm_num
  · rw [liouville85] <;> norm_num
  · rw [liouville86] <;> norm_num
  · rw [liouville87] <;> norm_num
  · rw [liouville88] <;> norm_num
  · rw [liouville89] <;> norm_num
  · rw [liouville90] <;> norm_num
  · rw [liouville91] <;> norm_num
  · rw [liouville92] <;> norm_num
  · rw [liouville93] <;> norm_num
  · rw [liouville94] <;> norm_num
  · rw [liouville95] <;> norm_num
  · rw [liouville96] <;> norm_num
  · rw [liouville97] <;> norm_num
  · rw [liouville98] <;> norm_num
  · rw [liouville99] <;> norm_num
  · rw [liouville100] <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
