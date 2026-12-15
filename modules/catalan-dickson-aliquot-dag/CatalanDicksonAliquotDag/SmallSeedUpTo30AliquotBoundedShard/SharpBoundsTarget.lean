import CatalanDicksonAliquotDag.Specs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace CatalanDicksonAliquotDag.SmallSeedUpTo30AliquotBoundedShard

open Specs

/- Restricts the verified transition certificates of CrowdSharp record 57478
   to the 42 values reachable from a seed at most 30. -/

private theorem aliquot_sigma (n : ℕ) : aliquotStep n = ArithmeticFunction.sigma 1 n - n := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  exact (Nat.add_sub_cancel _ _).symm

private theorem edge_of_sigma {n m s : ℕ} (hs : ArithmeticFunction.sigma 1 n = s)
    (hm : s - n = m) : aliquotStep n = m := by
  rw [aliquot_sigma, hs, hm]

private theorem sigma_compose {a b x y : ℕ} (hab : Nat.Coprime a b)
    (ha : ArithmeticFunction.sigma 1 a = x) (hb : ArithmeticFunction.sigma 1 b = y) :
    ArithmeticFunction.sigma 1 (a*b) = x*y := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab, ha, hb]

private theorem sigma_11_1 : ArithmeticFunction.sigma 1 ((11 : ℕ)^1) = 12 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 11 by norm_num)]
  decide +kernel

private theorem sigma_13_1 : ArithmeticFunction.sigma 1 ((13 : ℕ)^1) = 14 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 13 by norm_num)]
  decide +kernel

private theorem sigma_17_1 : ArithmeticFunction.sigma 1 ((17 : ℕ)^1) = 18 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 17 by norm_num)]
  decide +kernel

private theorem sigma_19_1 : ArithmeticFunction.sigma 1 ((19 : ℕ)^1) = 20 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 19 by norm_num)]
  decide +kernel

private theorem sigma_23_1 : ArithmeticFunction.sigma 1 ((23 : ℕ)^1) = 24 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 23 by norm_num)]
  decide +kernel

private theorem sigma_29_1 : ArithmeticFunction.sigma 1 ((29 : ℕ)^1) = 30 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 29 by norm_num)]
  decide +kernel

private theorem sigma_2_1 : ArithmeticFunction.sigma 1 ((2 : ℕ)^1) = 3 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 2 by norm_num)]
  decide +kernel

private theorem sigma_2_2 : ArithmeticFunction.sigma 1 ((2 : ℕ)^2) = 7 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 2 by norm_num)]
  decide +kernel

private theorem sigma_2_3 : ArithmeticFunction.sigma 1 ((2 : ℕ)^3) = 15 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 2 by norm_num)]
  decide +kernel

private theorem sigma_2_4 : ArithmeticFunction.sigma 1 ((2 : ℕ)^4) = 31 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 2 by norm_num)]
  decide +kernel

private theorem sigma_37_1 : ArithmeticFunction.sigma 1 ((37 : ℕ)^1) = 38 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 37 by norm_num)]
  decide +kernel

private theorem sigma_3_1 : ArithmeticFunction.sigma 1 ((3 : ℕ)^1) = 4 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num)]
  decide +kernel

private theorem sigma_3_2 : ArithmeticFunction.sigma 1 ((3 : ℕ)^2) = 13 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num)]
  decide +kernel

private theorem sigma_3_3 : ArithmeticFunction.sigma 1 ((3 : ℕ)^3) = 40 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num)]
  decide +kernel

private theorem sigma_5_1 : ArithmeticFunction.sigma 1 ((5 : ℕ)^1) = 6 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num)]
  decide +kernel

private theorem sigma_5_2 : ArithmeticFunction.sigma 1 ((5 : ℕ)^2) = 31 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num)]
  decide +kernel

private theorem sigma_7_1 : ArithmeticFunction.sigma 1 ((7 : ℕ)^1) = 8 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 7 by norm_num)]
  decide +kernel

private theorem edge_0 : aliquotStep 0 = 0 := by simp [aliquotStep, Nat.properDivisors_one]

private theorem edge_1 : aliquotStep 1 = 0 := by simp [aliquotStep, Nat.properDivisors_one]

private theorem edge_2 : aliquotStep 2 = 1 := by
  have hs : ArithmeticFunction.sigma 1 2 = 3 := calc
    _ = ArithmeticFunction.sigma 1 ((2 : ℕ)^1) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := sigma_2_1
  exact edge_of_sigma hs rfl

private theorem edge_3 : aliquotStep 3 = 1 := by
  have hs : ArithmeticFunction.sigma 1 3 = 4 := calc
    _ = ArithmeticFunction.sigma 1 ((3 : ℕ)^1) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := sigma_3_1
  exact edge_of_sigma hs rfl

private theorem edge_4 : aliquotStep 4 = 3 := by
  have hs : ArithmeticFunction.sigma 1 4 = 7 := calc
    _ = ArithmeticFunction.sigma 1 ((2 : ℕ)^2) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := sigma_2_2
  exact edge_of_sigma hs rfl

private theorem edge_5 : aliquotStep 5 = 1 := by
  have hs : ArithmeticFunction.sigma 1 5 = 6 := calc
    _ = ArithmeticFunction.sigma 1 ((5 : ℕ)^1) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := sigma_5_1
  exact edge_of_sigma hs rfl

private theorem edge_6 : aliquotStep 6 = 6 := by
  have hs : ArithmeticFunction.sigma 1 6 = 12 := calc
    _ = ArithmeticFunction.sigma 1 (((2 : ℕ)^1) * ((3 : ℕ)^1)) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_2_1 sigma_3_1)
  exact edge_of_sigma hs rfl

private theorem edge_7 : aliquotStep 7 = 1 := by
  have hs : ArithmeticFunction.sigma 1 7 = 8 := calc
    _ = ArithmeticFunction.sigma 1 ((7 : ℕ)^1) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := sigma_7_1
  exact edge_of_sigma hs rfl

private theorem edge_8 : aliquotStep 8 = 7 := by
  have hs : ArithmeticFunction.sigma 1 8 = 15 := calc
    _ = ArithmeticFunction.sigma 1 ((2 : ℕ)^3) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := sigma_2_3
  exact edge_of_sigma hs rfl

private theorem edge_9 : aliquotStep 9 = 4 := by
  have hs : ArithmeticFunction.sigma 1 9 = 13 := calc
    _ = ArithmeticFunction.sigma 1 ((3 : ℕ)^2) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := sigma_3_2
  exact edge_of_sigma hs rfl

private theorem edge_10 : aliquotStep 10 = 8 := by
  have hs : ArithmeticFunction.sigma 1 10 = 18 := calc
    _ = ArithmeticFunction.sigma 1 (((2 : ℕ)^1) * ((5 : ℕ)^1)) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_2_1 sigma_5_1)
  exact edge_of_sigma hs rfl

private theorem edge_11 : aliquotStep 11 = 1 := by
  have hs : ArithmeticFunction.sigma 1 11 = 12 := calc
    _ = ArithmeticFunction.sigma 1 ((11 : ℕ)^1) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := sigma_11_1
  exact edge_of_sigma hs rfl

private theorem edge_12 : aliquotStep 12 = 16 := by
  have hs : ArithmeticFunction.sigma 1 12 = 28 := calc
    _ = ArithmeticFunction.sigma 1 (((2 : ℕ)^2) * ((3 : ℕ)^1)) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_2_2 sigma_3_1)
  exact edge_of_sigma hs rfl

private theorem edge_13 : aliquotStep 13 = 1 := by
  have hs : ArithmeticFunction.sigma 1 13 = 14 := calc
    _ = ArithmeticFunction.sigma 1 ((13 : ℕ)^1) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := sigma_13_1
  exact edge_of_sigma hs rfl

private theorem edge_14 : aliquotStep 14 = 10 := by
  have hs : ArithmeticFunction.sigma 1 14 = 24 := calc
    _ = ArithmeticFunction.sigma 1 (((2 : ℕ)^1) * ((7 : ℕ)^1)) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_2_1 sigma_7_1)
  exact edge_of_sigma hs rfl

private theorem edge_15 : aliquotStep 15 = 9 := by
  have hs : ArithmeticFunction.sigma 1 15 = 24 := calc
    _ = ArithmeticFunction.sigma 1 (((3 : ℕ)^1) * ((5 : ℕ)^1)) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_3_1 sigma_5_1)
  exact edge_of_sigma hs rfl

private theorem edge_16 : aliquotStep 16 = 15 := by
  have hs : ArithmeticFunction.sigma 1 16 = 31 := calc
    _ = ArithmeticFunction.sigma 1 ((2 : ℕ)^4) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := sigma_2_4
  exact edge_of_sigma hs rfl

private theorem edge_17 : aliquotStep 17 = 1 := by
  have hs : ArithmeticFunction.sigma 1 17 = 18 := calc
    _ = ArithmeticFunction.sigma 1 ((17 : ℕ)^1) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := sigma_17_1
  exact edge_of_sigma hs rfl

private theorem edge_18 : aliquotStep 18 = 21 := by
  have hs : ArithmeticFunction.sigma 1 18 = 39 := calc
    _ = ArithmeticFunction.sigma 1 (((2 : ℕ)^1) * ((3 : ℕ)^2)) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_2_1 sigma_3_2)
  exact edge_of_sigma hs rfl

private theorem edge_19 : aliquotStep 19 = 1 := by
  have hs : ArithmeticFunction.sigma 1 19 = 20 := calc
    _ = ArithmeticFunction.sigma 1 ((19 : ℕ)^1) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := sigma_19_1
  exact edge_of_sigma hs rfl

private theorem edge_20 : aliquotStep 20 = 22 := by
  have hs : ArithmeticFunction.sigma 1 20 = 42 := calc
    _ = ArithmeticFunction.sigma 1 (((2 : ℕ)^2) * ((5 : ℕ)^1)) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_2_2 sigma_5_1)
  exact edge_of_sigma hs rfl

private theorem edge_21 : aliquotStep 21 = 11 := by
  have hs : ArithmeticFunction.sigma 1 21 = 32 := calc
    _ = ArithmeticFunction.sigma 1 (((3 : ℕ)^1) * ((7 : ℕ)^1)) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_3_1 sigma_7_1)
  exact edge_of_sigma hs rfl

private theorem edge_22 : aliquotStep 22 = 14 := by
  have hs : ArithmeticFunction.sigma 1 22 = 36 := calc
    _ = ArithmeticFunction.sigma 1 (((2 : ℕ)^1) * ((11 : ℕ)^1)) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_2_1 sigma_11_1)
  exact edge_of_sigma hs rfl

private theorem edge_23 : aliquotStep 23 = 1 := by
  have hs : ArithmeticFunction.sigma 1 23 = 24 := calc
    _ = ArithmeticFunction.sigma 1 ((23 : ℕ)^1) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := sigma_23_1
  exact edge_of_sigma hs rfl

private theorem edge_24 : aliquotStep 24 = 36 := by
  have hs : ArithmeticFunction.sigma 1 24 = 60 := calc
    _ = ArithmeticFunction.sigma 1 (((2 : ℕ)^3) * ((3 : ℕ)^1)) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_2_3 sigma_3_1)
  exact edge_of_sigma hs rfl

private theorem edge_25 : aliquotStep 25 = 6 := by
  have hs : ArithmeticFunction.sigma 1 25 = 31 := calc
    _ = ArithmeticFunction.sigma 1 ((5 : ℕ)^2) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := sigma_5_2
  exact edge_of_sigma hs rfl

private theorem edge_26 : aliquotStep 26 = 16 := by
  have hs : ArithmeticFunction.sigma 1 26 = 42 := calc
    _ = ArithmeticFunction.sigma 1 (((2 : ℕ)^1) * ((13 : ℕ)^1)) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_2_1 sigma_13_1)
  exact edge_of_sigma hs rfl

private theorem edge_27 : aliquotStep 27 = 13 := by
  have hs : ArithmeticFunction.sigma 1 27 = 40 := calc
    _ = ArithmeticFunction.sigma 1 ((3 : ℕ)^3) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := sigma_3_3
  exact edge_of_sigma hs rfl

private theorem edge_28 : aliquotStep 28 = 28 := by
  have hs : ArithmeticFunction.sigma 1 28 = 56 := calc
    _ = ArithmeticFunction.sigma 1 (((2 : ℕ)^2) * ((7 : ℕ)^1)) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_2_2 sigma_7_1)
  exact edge_of_sigma hs rfl

private theorem edge_29 : aliquotStep 29 = 1 := by
  have hs : ArithmeticFunction.sigma 1 29 = 30 := calc
    _ = ArithmeticFunction.sigma 1 ((29 : ℕ)^1) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := sigma_29_1
  exact edge_of_sigma hs rfl

private theorem edge_30 : aliquotStep 30 = 42 := by
  have hs : ArithmeticFunction.sigma 1 30 = 72 := calc
    _ = ArithmeticFunction.sigma 1 (((2 : ℕ)^1) * (((3 : ℕ)^1) * ((5 : ℕ)^1))) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_2_1 (sigma_compose (by decide +kernel) sigma_3_1 sigma_5_1))
  exact edge_of_sigma hs rfl

private theorem edge_33 : aliquotStep 33 = 15 := by
  have hs : ArithmeticFunction.sigma 1 33 = 48 := calc
    _ = ArithmeticFunction.sigma 1 (((3 : ℕ)^1) * ((11 : ℕ)^1)) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_3_1 sigma_11_1)
  exact edge_of_sigma hs rfl

private theorem edge_36 : aliquotStep 36 = 55 := by
  have hs : ArithmeticFunction.sigma 1 36 = 91 := calc
    _ = ArithmeticFunction.sigma 1 (((2 : ℕ)^2) * ((3 : ℕ)^2)) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_2_2 sigma_3_2)
  exact edge_of_sigma hs rfl

private theorem edge_42 : aliquotStep 42 = 54 := by
  have hs : ArithmeticFunction.sigma 1 42 = 96 := calc
    _ = ArithmeticFunction.sigma 1 (((2 : ℕ)^1) * (((3 : ℕ)^1) * ((7 : ℕ)^1))) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_2_1 (sigma_compose (by decide +kernel) sigma_3_1 sigma_7_1))
  exact edge_of_sigma hs rfl

private theorem edge_45 : aliquotStep 45 = 33 := by
  have hs : ArithmeticFunction.sigma 1 45 = 78 := calc
    _ = ArithmeticFunction.sigma 1 (((3 : ℕ)^2) * ((5 : ℕ)^1)) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_3_2 sigma_5_1)
  exact edge_of_sigma hs rfl

private theorem edge_54 : aliquotStep 54 = 66 := by
  have hs : ArithmeticFunction.sigma 1 54 = 120 := calc
    _ = ArithmeticFunction.sigma 1 (((2 : ℕ)^1) * ((3 : ℕ)^3)) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_2_1 sigma_3_3)
  exact edge_of_sigma hs rfl

private theorem edge_55 : aliquotStep 55 = 17 := by
  have hs : ArithmeticFunction.sigma 1 55 = 72 := calc
    _ = ArithmeticFunction.sigma 1 (((5 : ℕ)^1) * ((11 : ℕ)^1)) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_5_1 sigma_11_1)
  exact edge_of_sigma hs rfl

private theorem edge_66 : aliquotStep 66 = 78 := by
  have hs : ArithmeticFunction.sigma 1 66 = 144 := calc
    _ = ArithmeticFunction.sigma 1 (((2 : ℕ)^1) * (((3 : ℕ)^1) * ((11 : ℕ)^1))) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_2_1 (sigma_compose (by decide +kernel) sigma_3_1 sigma_11_1))
  exact edge_of_sigma hs rfl

private theorem edge_78 : aliquotStep 78 = 90 := by
  have hs : ArithmeticFunction.sigma 1 78 = 168 := calc
    _ = ArithmeticFunction.sigma 1 (((2 : ℕ)^1) * (((3 : ℕ)^1) * ((13 : ℕ)^1))) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_2_1 (sigma_compose (by decide +kernel) sigma_3_1 sigma_13_1))
  exact edge_of_sigma hs rfl

private theorem edge_90 : aliquotStep 90 = 144 := by
  have hs : ArithmeticFunction.sigma 1 90 = 234 := calc
    _ = ArithmeticFunction.sigma 1 (((2 : ℕ)^1) * (((3 : ℕ)^2) * ((5 : ℕ)^1))) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_2_1 (sigma_compose (by decide +kernel) sigma_3_2 sigma_5_1))
  exact edge_of_sigma hs rfl

private theorem edge_144 : aliquotStep 144 = 259 := by
  have hs : ArithmeticFunction.sigma 1 144 = 403 := calc
    _ = ArithmeticFunction.sigma 1 (((2 : ℕ)^4) * ((3 : ℕ)^2)) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_2_4 sigma_3_2)
  exact edge_of_sigma hs rfl

private theorem edge_259 : aliquotStep 259 = 45 := by
  have hs : ArithmeticFunction.sigma 1 259 = 304 := calc
    _ = ArithmeticFunction.sigma 1 (((7 : ℕ)^1) * ((37 : ℕ)^1)) := congrArg (ArithmeticFunction.sigma 1) rfl
    _ = _ := (sigma_compose (by decide +kernel) sigma_7_1 sigma_37_1)
  exact edge_of_sigma hs rfl

private def reachable : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 36, 42, 45, 54, 55, 66, 78, 90, 144, 259]

private theorem reachable_closed {n : ℕ} (hn : n ∈ reachable) :
    aliquotStep n ∈ reachable := by
  simp only [reachable, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [edge_0]
    simp [reachable]
  · rw [edge_1]
    simp [reachable]
  · rw [edge_2]
    simp [reachable]
  · rw [edge_3]
    simp [reachable]
  · rw [edge_4]
    simp [reachable]
  · rw [edge_5]
    simp [reachable]
  · rw [edge_6]
    simp [reachable]
  · rw [edge_7]
    simp [reachable]
  · rw [edge_8]
    simp [reachable]
  · rw [edge_9]
    simp [reachable]
  · rw [edge_10]
    simp [reachable]
  · rw [edge_11]
    simp [reachable]
  · rw [edge_12]
    simp [reachable]
  · rw [edge_13]
    simp [reachable]
  · rw [edge_14]
    simp [reachable]
  · rw [edge_15]
    simp [reachable]
  · rw [edge_16]
    simp [reachable]
  · rw [edge_17]
    simp [reachable]
  · rw [edge_18]
    simp [reachable]
  · rw [edge_19]
    simp [reachable]
  · rw [edge_20]
    simp [reachable]
  · rw [edge_21]
    simp [reachable]
  · rw [edge_22]
    simp [reachable]
  · rw [edge_23]
    simp [reachable]
  · rw [edge_24]
    simp [reachable]
  · rw [edge_25]
    simp [reachable]
  · rw [edge_26]
    simp [reachable]
  · rw [edge_27]
    simp [reachable]
  · rw [edge_28]
    simp [reachable]
  · rw [edge_29]
    simp [reachable]
  · rw [edge_30]
    simp [reachable]
  · rw [edge_33]
    simp [reachable]
  · rw [edge_36]
    simp [reachable]
  · rw [edge_42]
    simp [reachable]
  · rw [edge_45]
    simp [reachable]
  · rw [edge_54]
    simp [reachable]
  · rw [edge_55]
    simp [reachable]
  · rw [edge_66]
    simp [reachable]
  · rw [edge_78]
    simp [reachable]
  · rw [edge_90]
    simp [reachable]
  · rw [edge_144]
    simp [reachable]
  · rw [edge_259]
    simp [reachable]

private theorem reachable_bound {n : ℕ} (hn : n ∈ reachable) : n ≤ 259 := by
  simp only [reachable, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem small_30_aliquot_shard_ok : SmallSeedUpTo30AliquotBoundedShardSpec := by
  intro n hn
  have hstart : n ∈ reachable := by
    interval_cases n <;> simp [reachable]
  refine ⟨259, ?_⟩
  intro k
  apply reachable_bound
  induction k with
  | zero => exact hstart
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact reachable_closed ih

#print axioms small_30_aliquot_shard_ok

end CatalanDicksonAliquotDag.SmallSeedUpTo30AliquotBoundedShard
