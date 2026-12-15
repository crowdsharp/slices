import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.PowMod
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 400000

private theorem prime3 : Nat.Prime 3 := by norm_num

private theorem wPrime3 : Nat.Prime ((2 ^ 3 + 1) / 3) := by
  change Nat.Prime 3
  exact prime3

private theorem prime11 : Nat.Prime 11 := by norm_num

private theorem wPrime5 : Nat.Prime ((2 ^ 5 + 1) / 3) := by
  change Nat.Prime 11
  exact prime11

private theorem prime43 : Nat.Prime 43 := by norm_num

private theorem wPrime7 : Nat.Prime ((2 ^ 7 + 1) / 3) := by
  change Nat.Prime 43
  exact prime43

private theorem prime683 : Nat.Prime 683 := by norm_num

private theorem wPrime11 : Nat.Prime ((2 ^ 11 + 1) / 3) := by
  change Nat.Prime 683
  exact prime683

private theorem prime2731 : Nat.Prime 2731 := by norm_num

private theorem wPrime13 : Nat.Prime ((2 ^ 13 + 1) / 3) := by
  change Nat.Prime 2731
  exact prime2731

private theorem prime2 : Nat.Prime 2 := by norm_num

private theorem prime5 : Nat.Prime 5 := by norm_num

private theorem prime17 : Nat.Prime 17 := by norm_num

private theorem prime257 : Nat.Prime 257 := by norm_num

private theorem mod_43691_43690 : (6 : ZMod 43691) ^ (43690 : ℕ) = 1 := by
  have h1 : (6 : ZMod 43691) ^ (1 : ℕ) = 6 := rfl
  have h2 : (6 : ZMod 43691) ^ (2 : ℕ) = 36 := calc
    _ = (6 : ZMod 43691) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 1 * (6 : ZMod 43691) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h5 : (6 : ZMod 43691) ^ (5 : ℕ) = 7776 := calc
    _ = (6 : ZMod 43691) ^ (2 + 2 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 2 * (6 : ZMod 43691) ^ 2 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h10 : (6 : ZMod 43691) ^ (10 : ℕ) = 41523 := calc
    _ = (6 : ZMod 43691) ^ (5 + 5 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 5 * (6 : ZMod 43691) ^ 5 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5] <;> rfl
  have h21 : (6 : ZMod 43691) ^ (21 : ℕ) = 20649 := calc
    _ = (6 : ZMod 43691) ^ (10 + 10 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 10 * (6 : ZMod 43691) ^ 10 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10] <;> rfl
  have h42 : (6 : ZMod 43691) ^ (42 : ℕ) = 732 := calc
    _ = (6 : ZMod 43691) ^ (21 + 21 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 21 * (6 : ZMod 43691) ^ 21 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21] <;> rfl
  have h85 : (6 : ZMod 43691) ^ (85 : ℕ) = 25501 := calc
    _ = (6 : ZMod 43691) ^ (42 + 42 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 42 * (6 : ZMod 43691) ^ 42 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h42] <;> rfl
  have h170 : (6 : ZMod 43691) ^ (170 : ℕ) = 4157 := calc
    _ = (6 : ZMod 43691) ^ (85 + 85 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 85 * (6 : ZMod 43691) ^ 85 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h85] <;> rfl
  have h341 : (6 : ZMod 43691) ^ (341 : ℕ) = 5151 := calc
    _ = (6 : ZMod 43691) ^ (170 + 170 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 170 * (6 : ZMod 43691) ^ 170 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h170] <;> rfl
  have h682 : (6 : ZMod 43691) ^ (682 : ℕ) = 12364 := calc
    _ = (6 : ZMod 43691) ^ (341 + 341 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 341 * (6 : ZMod 43691) ^ 341 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h341] <;> rfl
  have h1365 : (6 : ZMod 43691) ^ (1365 : ℕ) = 5813 := calc
    _ = (6 : ZMod 43691) ^ (682 + 682 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 682 * (6 : ZMod 43691) ^ 682 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h682] <;> rfl
  have h2730 : (6 : ZMod 43691) ^ (2730 : ℕ) = 17826 := calc
    _ = (6 : ZMod 43691) ^ (1365 + 1365 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 1365 * (6 : ZMod 43691) ^ 1365 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1365] <;> rfl
  have h5461 : (6 : ZMod 43691) ^ (5461 : ℕ) = 9798 := calc
    _ = (6 : ZMod 43691) ^ (2730 + 2730 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 2730 * (6 : ZMod 43691) ^ 2730 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2730] <;> rfl
  have h10922 : (6 : ZMod 43691) ^ (10922 : ℕ) = 11677 := calc
    _ = (6 : ZMod 43691) ^ (5461 + 5461 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 5461 * (6 : ZMod 43691) ^ 5461 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5461] <;> rfl
  have h21845 : (6 : ZMod 43691) ^ (21845 : ℕ) = 43690 := calc
    _ = (6 : ZMod 43691) ^ (10922 + 10922 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 10922 * (6 : ZMod 43691) ^ 10922 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10922] <;> rfl
  have h43690 : (6 : ZMod 43691) ^ (43690 : ℕ) = 1 := calc
    _ = (6 : ZMod 43691) ^ (21845 + 21845 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 21845 * (6 : ZMod 43691) ^ 21845 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21845] <;> rfl
  exact h43690

private theorem mod_43691_21845 : (6 : ZMod 43691) ^ (21845 : ℕ) = 43690 := by
  have h1 : (6 : ZMod 43691) ^ (1 : ℕ) = 6 := rfl
  have h2 : (6 : ZMod 43691) ^ (2 : ℕ) = 36 := calc
    _ = (6 : ZMod 43691) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 1 * (6 : ZMod 43691) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h5 : (6 : ZMod 43691) ^ (5 : ℕ) = 7776 := calc
    _ = (6 : ZMod 43691) ^ (2 + 2 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 2 * (6 : ZMod 43691) ^ 2 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h10 : (6 : ZMod 43691) ^ (10 : ℕ) = 41523 := calc
    _ = (6 : ZMod 43691) ^ (5 + 5 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 5 * (6 : ZMod 43691) ^ 5 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5] <;> rfl
  have h21 : (6 : ZMod 43691) ^ (21 : ℕ) = 20649 := calc
    _ = (6 : ZMod 43691) ^ (10 + 10 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 10 * (6 : ZMod 43691) ^ 10 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10] <;> rfl
  have h42 : (6 : ZMod 43691) ^ (42 : ℕ) = 732 := calc
    _ = (6 : ZMod 43691) ^ (21 + 21 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 21 * (6 : ZMod 43691) ^ 21 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21] <;> rfl
  have h85 : (6 : ZMod 43691) ^ (85 : ℕ) = 25501 := calc
    _ = (6 : ZMod 43691) ^ (42 + 42 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 42 * (6 : ZMod 43691) ^ 42 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h42] <;> rfl
  have h170 : (6 : ZMod 43691) ^ (170 : ℕ) = 4157 := calc
    _ = (6 : ZMod 43691) ^ (85 + 85 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 85 * (6 : ZMod 43691) ^ 85 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h85] <;> rfl
  have h341 : (6 : ZMod 43691) ^ (341 : ℕ) = 5151 := calc
    _ = (6 : ZMod 43691) ^ (170 + 170 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 170 * (6 : ZMod 43691) ^ 170 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h170] <;> rfl
  have h682 : (6 : ZMod 43691) ^ (682 : ℕ) = 12364 := calc
    _ = (6 : ZMod 43691) ^ (341 + 341 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 341 * (6 : ZMod 43691) ^ 341 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h341] <;> rfl
  have h1365 : (6 : ZMod 43691) ^ (1365 : ℕ) = 5813 := calc
    _ = (6 : ZMod 43691) ^ (682 + 682 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 682 * (6 : ZMod 43691) ^ 682 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h682] <;> rfl
  have h2730 : (6 : ZMod 43691) ^ (2730 : ℕ) = 17826 := calc
    _ = (6 : ZMod 43691) ^ (1365 + 1365 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 1365 * (6 : ZMod 43691) ^ 1365 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1365] <;> rfl
  have h5461 : (6 : ZMod 43691) ^ (5461 : ℕ) = 9798 := calc
    _ = (6 : ZMod 43691) ^ (2730 + 2730 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 2730 * (6 : ZMod 43691) ^ 2730 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2730] <;> rfl
  have h10922 : (6 : ZMod 43691) ^ (10922 : ℕ) = 11677 := calc
    _ = (6 : ZMod 43691) ^ (5461 + 5461 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 5461 * (6 : ZMod 43691) ^ 5461 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5461] <;> rfl
  have h21845 : (6 : ZMod 43691) ^ (21845 : ℕ) = 43690 := calc
    _ = (6 : ZMod 43691) ^ (10922 + 10922 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 10922 * (6 : ZMod 43691) ^ 10922 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10922] <;> rfl
  exact h21845

private theorem mod_43691_8738 : (6 : ZMod 43691) ^ (8738 : ℕ) = 39106 := by
  have h1 : (6 : ZMod 43691) ^ (1 : ℕ) = 6 := rfl
  have h2 : (6 : ZMod 43691) ^ (2 : ℕ) = 36 := calc
    _ = (6 : ZMod 43691) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 1 * (6 : ZMod 43691) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h4 : (6 : ZMod 43691) ^ (4 : ℕ) = 1296 := calc
    _ = (6 : ZMod 43691) ^ (2 + 2 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 2 * (6 : ZMod 43691) ^ 2 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h8 : (6 : ZMod 43691) ^ (8 : ℕ) = 19358 := calc
    _ = (6 : ZMod 43691) ^ (4 + 4 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 4 * (6 : ZMod 43691) ^ 4 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4] <;> rfl
  have h17 : (6 : ZMod 43691) ^ (17 : ℕ) = 10433 := calc
    _ = (6 : ZMod 43691) ^ (8 + 8 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 8 * (6 : ZMod 43691) ^ 8 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8] <;> rfl
  have h34 : (6 : ZMod 43691) ^ (34 : ℕ) = 13208 := calc
    _ = (6 : ZMod 43691) ^ (17 + 17 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 17 * (6 : ZMod 43691) ^ 17 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h17] <;> rfl
  have h68 : (6 : ZMod 43691) ^ (68 : ℕ) = 36792 := calc
    _ = (6 : ZMod 43691) ^ (34 + 34 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 34 * (6 : ZMod 43691) ^ 34 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h34] <;> rfl
  have h136 : (6 : ZMod 43691) ^ (136 : ℕ) = 16702 := calc
    _ = (6 : ZMod 43691) ^ (68 + 68 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 68 * (6 : ZMod 43691) ^ 68 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h68] <;> rfl
  have h273 : (6 : ZMod 43691) ^ (273 : ℕ) = 25996 := calc
    _ = (6 : ZMod 43691) ^ (136 + 136 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 136 * (6 : ZMod 43691) ^ 136 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h136] <;> rfl
  have h546 : (6 : ZMod 43691) ^ (546 : ℕ) = 23319 := calc
    _ = (6 : ZMod 43691) ^ (273 + 273 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 273 * (6 : ZMod 43691) ^ 273 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h273] <;> rfl
  have h1092 : (6 : ZMod 43691) ^ (1092 : ℕ) = 41266 := calc
    _ = (6 : ZMod 43691) ^ (546 + 546 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 546 * (6 : ZMod 43691) ^ 546 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h546] <;> rfl
  have h2184 : (6 : ZMod 43691) ^ (2184 : ℕ) = 26031 := calc
    _ = (6 : ZMod 43691) ^ (1092 + 1092 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 1092 * (6 : ZMod 43691) ^ 1092 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1092] <;> rfl
  have h4369 : (6 : ZMod 43691) ^ (4369 : ℕ) = 11761 := calc
    _ = (6 : ZMod 43691) ^ (2184 + 2184 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 2184 * (6 : ZMod 43691) ^ 2184 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2184] <;> rfl
  have h8738 : (6 : ZMod 43691) ^ (8738 : ℕ) = 39106 := calc
    _ = (6 : ZMod 43691) ^ (4369 + 4369 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 4369 * (6 : ZMod 43691) ^ 4369 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4369] <;> rfl
  exact h8738

private theorem mod_43691_2570 : (6 : ZMod 43691) ^ (2570 : ℕ) = 21845 := by
  have h1 : (6 : ZMod 43691) ^ (1 : ℕ) = 6 := rfl
  have h2 : (6 : ZMod 43691) ^ (2 : ℕ) = 36 := calc
    _ = (6 : ZMod 43691) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 1 * (6 : ZMod 43691) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h5 : (6 : ZMod 43691) ^ (5 : ℕ) = 7776 := calc
    _ = (6 : ZMod 43691) ^ (2 + 2 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 2 * (6 : ZMod 43691) ^ 2 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h10 : (6 : ZMod 43691) ^ (10 : ℕ) = 41523 := calc
    _ = (6 : ZMod 43691) ^ (5 + 5 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 5 * (6 : ZMod 43691) ^ 5 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5] <;> rfl
  have h20 : (6 : ZMod 43691) ^ (20 : ℕ) = 25287 := calc
    _ = (6 : ZMod 43691) ^ (10 + 10 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 10 * (6 : ZMod 43691) ^ 10 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10] <;> rfl
  have h40 : (6 : ZMod 43691) ^ (40 : ℕ) = 14584 := calc
    _ = (6 : ZMod 43691) ^ (20 + 20 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 20 * (6 : ZMod 43691) ^ 20 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h20] <;> rfl
  have h80 : (6 : ZMod 43691) ^ (80 : ℕ) = 5268 := calc
    _ = (6 : ZMod 43691) ^ (40 + 40 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 40 * (6 : ZMod 43691) ^ 40 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h40] <;> rfl
  have h160 : (6 : ZMod 43691) ^ (160 : ℕ) = 8039 := calc
    _ = (6 : ZMod 43691) ^ (80 + 80 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 80 * (6 : ZMod 43691) ^ 80 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h80] <;> rfl
  have h321 : (6 : ZMod 43691) ^ (321 : ℕ) = 39192 := calc
    _ = (6 : ZMod 43691) ^ (160 + 160 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 160 * (6 : ZMod 43691) ^ 160 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h160] <;> rfl
  have h642 : (6 : ZMod 43691) ^ (642 : ℕ) = 12068 := calc
    _ = (6 : ZMod 43691) ^ (321 + 321 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 321 * (6 : ZMod 43691) ^ 321 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h321] <;> rfl
  have h1285 : (6 : ZMod 43691) ^ (1285 : ℕ) = 43435 := calc
    _ = (6 : ZMod 43691) ^ (642 + 642 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 642 * (6 : ZMod 43691) ^ 642 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h642] <;> rfl
  have h2570 : (6 : ZMod 43691) ^ (2570 : ℕ) = 21845 := calc
    _ = (6 : ZMod 43691) ^ (1285 + 1285 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 1285 * (6 : ZMod 43691) ^ 1285 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1285] <;> rfl
  exact h2570

private theorem mod_43691_170 : (6 : ZMod 43691) ^ (170 : ℕ) = 4157 := by
  have h1 : (6 : ZMod 43691) ^ (1 : ℕ) = 6 := rfl
  have h2 : (6 : ZMod 43691) ^ (2 : ℕ) = 36 := calc
    _ = (6 : ZMod 43691) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 1 * (6 : ZMod 43691) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h5 : (6 : ZMod 43691) ^ (5 : ℕ) = 7776 := calc
    _ = (6 : ZMod 43691) ^ (2 + 2 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 2 * (6 : ZMod 43691) ^ 2 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h10 : (6 : ZMod 43691) ^ (10 : ℕ) = 41523 := calc
    _ = (6 : ZMod 43691) ^ (5 + 5 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 5 * (6 : ZMod 43691) ^ 5 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5] <;> rfl
  have h21 : (6 : ZMod 43691) ^ (21 : ℕ) = 20649 := calc
    _ = (6 : ZMod 43691) ^ (10 + 10 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 10 * (6 : ZMod 43691) ^ 10 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10] <;> rfl
  have h42 : (6 : ZMod 43691) ^ (42 : ℕ) = 732 := calc
    _ = (6 : ZMod 43691) ^ (21 + 21 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 21 * (6 : ZMod 43691) ^ 21 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21] <;> rfl
  have h85 : (6 : ZMod 43691) ^ (85 : ℕ) = 25501 := calc
    _ = (6 : ZMod 43691) ^ (42 + 42 + 1 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 42 * (6 : ZMod 43691) ^ 42 * (6 : ZMod 43691) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h42] <;> rfl
  have h170 : (6 : ZMod 43691) ^ (170 : ℕ) = 4157 := calc
    _ = (6 : ZMod 43691) ^ (85 + 85 : ℕ) := congrArg (fun e : ℕ => (6 : ZMod 43691) ^ e) (by rfl)
    _ = (6 : ZMod 43691) ^ 85 * (6 : ZMod 43691) ^ 85 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h85] <;> rfl
  exact h170

private theorem prime43691 : Nat.Prime 43691 := by
  apply lucas_primality 43691 (6 : ZMod 43691)
  · exact mod_43691_43690
  · intro q hprime hdvd
    change q ∣ 43690 at hdvd
    rw [show (43690 : ℕ) = 2 * 5 * 17 * 257 by rfl] at hdvd
    simp only [hprime.dvd_mul, Nat.prime_dvd_prime_iff_eq hprime prime2, Nat.prime_dvd_prime_iff_eq hprime prime5, Nat.prime_dvd_prime_iff_eq hprime prime17, Nat.prime_dvd_prime_iff_eq hprime prime257] at hdvd
    rcases hdvd with (((rfl | rfl) | rfl) | rfl)
    · change (6 : ZMod 43691) ^ (21845 : ℕ) ≠ 1
      rw [mod_43691_21845]
      decide +kernel
    · change (6 : ZMod 43691) ^ (8738 : ℕ) ≠ 1
      rw [mod_43691_8738]
      decide +kernel
    · change (6 : ZMod 43691) ^ (2570 : ℕ) ≠ 1
      rw [mod_43691_2570]
      decide +kernel
    · change (6 : ZMod 43691) ^ (170 : ℕ) ≠ 1
      rw [mod_43691_170]
      decide +kernel

private theorem wPrime17 : Nat.Prime ((2 ^ 17 + 1) / 3) := by
  change Nat.Prime 43691
  exact prime43691

private theorem prime7 : Nat.Prime 7 := by norm_num

private theorem prime19 : Nat.Prime 19 := by norm_num

private theorem prime73 : Nat.Prime 73 := by norm_num

private theorem mod_174763_174762 : (17 : ZMod 174763) ^ (174762 : ℕ) = 1 := by
  have h1 : (17 : ZMod 174763) ^ (1 : ℕ) = 17 := rfl
  have h2 : (17 : ZMod 174763) ^ (2 : ℕ) = 289 := calc
    _ = (17 : ZMod 174763) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 1 * (17 : ZMod 174763) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h5 : (17 : ZMod 174763) ^ (5 : ℕ) = 21753 := calc
    _ = (17 : ZMod 174763) ^ (2 + 2 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 2 * (17 : ZMod 174763) ^ 2 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h10 : (17 : ZMod 174763) ^ (10 : ℕ) = 109568 := calc
    _ = (17 : ZMod 174763) ^ (5 + 5 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 5 * (17 : ZMod 174763) ^ 5 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5] <;> rfl
  have h21 : (17 : ZMod 174763) ^ (21 : ℕ) = 135023 := calc
    _ = (17 : ZMod 174763) ^ (10 + 10 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 10 * (17 : ZMod 174763) ^ 10 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10] <;> rfl
  have h42 : (17 : ZMod 174763) ^ (42 : ℕ) = 109132 := calc
    _ = (17 : ZMod 174763) ^ (21 + 21 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 21 * (17 : ZMod 174763) ^ 21 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21] <;> rfl
  have h85 : (17 : ZMod 174763) ^ (85 : ℕ) = 57448 := calc
    _ = (17 : ZMod 174763) ^ (42 + 42 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 42 * (17 : ZMod 174763) ^ 42 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h42] <;> rfl
  have h170 : (17 : ZMod 174763) ^ (170 : ℕ) = 48212 := calc
    _ = (17 : ZMod 174763) ^ (85 + 85 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 85 * (17 : ZMod 174763) ^ 85 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h85] <;> rfl
  have h341 : (17 : ZMod 174763) ^ (341 : ℕ) = 134696 := calc
    _ = (17 : ZMod 174763) ^ (170 + 170 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 170 * (17 : ZMod 174763) ^ 170 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h170] <;> rfl
  have h682 : (17 : ZMod 174763) ^ (682 : ℕ) = 166334 := calc
    _ = (17 : ZMod 174763) ^ (341 + 341 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 341 * (17 : ZMod 174763) ^ 341 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h341] <;> rfl
  have h1365 : (17 : ZMod 174763) ^ (1365 : ℕ) = 29604 := calc
    _ = (17 : ZMod 174763) ^ (682 + 682 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 682 * (17 : ZMod 174763) ^ 682 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h682] <;> rfl
  have h2730 : (17 : ZMod 174763) ^ (2730 : ℕ) = 135134 := calc
    _ = (17 : ZMod 174763) ^ (1365 + 1365 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 1365 * (17 : ZMod 174763) ^ 1365 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1365] <;> rfl
  have h5461 : (17 : ZMod 174763) ^ (5461 : ℕ) = 110202 := calc
    _ = (17 : ZMod 174763) ^ (2730 + 2730 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 2730 * (17 : ZMod 174763) ^ 2730 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2730] <;> rfl
  have h10922 : (17 : ZMod 174763) ^ (10922 : ℕ) = 25171 := calc
    _ = (17 : ZMod 174763) ^ (5461 + 5461 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 5461 * (17 : ZMod 174763) ^ 5461 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5461] <;> rfl
  have h21845 : (17 : ZMod 174763) ^ (21845 : ℕ) = 28644 := calc
    _ = (17 : ZMod 174763) ^ (10922 + 10922 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 10922 * (17 : ZMod 174763) ^ 10922 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10922] <;> rfl
  have h43690 : (17 : ZMod 174763) ^ (43690 : ℕ) = 141214 := calc
    _ = (17 : ZMod 174763) ^ (21845 + 21845 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 21845 * (17 : ZMod 174763) ^ 21845 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21845] <;> rfl
  have h87381 : (17 : ZMod 174763) ^ (87381 : ℕ) = 174762 := calc
    _ = (17 : ZMod 174763) ^ (43690 + 43690 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 43690 * (17 : ZMod 174763) ^ 43690 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h43690] <;> rfl
  have h174762 : (17 : ZMod 174763) ^ (174762 : ℕ) = 1 := calc
    _ = (17 : ZMod 174763) ^ (87381 + 87381 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 87381 * (17 : ZMod 174763) ^ 87381 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h87381] <;> rfl
  exact h174762

private theorem mod_174763_87381 : (17 : ZMod 174763) ^ (87381 : ℕ) = 174762 := by
  have h1 : (17 : ZMod 174763) ^ (1 : ℕ) = 17 := rfl
  have h2 : (17 : ZMod 174763) ^ (2 : ℕ) = 289 := calc
    _ = (17 : ZMod 174763) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 1 * (17 : ZMod 174763) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h5 : (17 : ZMod 174763) ^ (5 : ℕ) = 21753 := calc
    _ = (17 : ZMod 174763) ^ (2 + 2 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 2 * (17 : ZMod 174763) ^ 2 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h10 : (17 : ZMod 174763) ^ (10 : ℕ) = 109568 := calc
    _ = (17 : ZMod 174763) ^ (5 + 5 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 5 * (17 : ZMod 174763) ^ 5 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5] <;> rfl
  have h21 : (17 : ZMod 174763) ^ (21 : ℕ) = 135023 := calc
    _ = (17 : ZMod 174763) ^ (10 + 10 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 10 * (17 : ZMod 174763) ^ 10 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10] <;> rfl
  have h42 : (17 : ZMod 174763) ^ (42 : ℕ) = 109132 := calc
    _ = (17 : ZMod 174763) ^ (21 + 21 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 21 * (17 : ZMod 174763) ^ 21 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21] <;> rfl
  have h85 : (17 : ZMod 174763) ^ (85 : ℕ) = 57448 := calc
    _ = (17 : ZMod 174763) ^ (42 + 42 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 42 * (17 : ZMod 174763) ^ 42 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h42] <;> rfl
  have h170 : (17 : ZMod 174763) ^ (170 : ℕ) = 48212 := calc
    _ = (17 : ZMod 174763) ^ (85 + 85 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 85 * (17 : ZMod 174763) ^ 85 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h85] <;> rfl
  have h341 : (17 : ZMod 174763) ^ (341 : ℕ) = 134696 := calc
    _ = (17 : ZMod 174763) ^ (170 + 170 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 170 * (17 : ZMod 174763) ^ 170 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h170] <;> rfl
  have h682 : (17 : ZMod 174763) ^ (682 : ℕ) = 166334 := calc
    _ = (17 : ZMod 174763) ^ (341 + 341 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 341 * (17 : ZMod 174763) ^ 341 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h341] <;> rfl
  have h1365 : (17 : ZMod 174763) ^ (1365 : ℕ) = 29604 := calc
    _ = (17 : ZMod 174763) ^ (682 + 682 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 682 * (17 : ZMod 174763) ^ 682 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h682] <;> rfl
  have h2730 : (17 : ZMod 174763) ^ (2730 : ℕ) = 135134 := calc
    _ = (17 : ZMod 174763) ^ (1365 + 1365 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 1365 * (17 : ZMod 174763) ^ 1365 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1365] <;> rfl
  have h5461 : (17 : ZMod 174763) ^ (5461 : ℕ) = 110202 := calc
    _ = (17 : ZMod 174763) ^ (2730 + 2730 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 2730 * (17 : ZMod 174763) ^ 2730 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2730] <;> rfl
  have h10922 : (17 : ZMod 174763) ^ (10922 : ℕ) = 25171 := calc
    _ = (17 : ZMod 174763) ^ (5461 + 5461 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 5461 * (17 : ZMod 174763) ^ 5461 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5461] <;> rfl
  have h21845 : (17 : ZMod 174763) ^ (21845 : ℕ) = 28644 := calc
    _ = (17 : ZMod 174763) ^ (10922 + 10922 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 10922 * (17 : ZMod 174763) ^ 10922 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10922] <;> rfl
  have h43690 : (17 : ZMod 174763) ^ (43690 : ℕ) = 141214 := calc
    _ = (17 : ZMod 174763) ^ (21845 + 21845 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 21845 * (17 : ZMod 174763) ^ 21845 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21845] <;> rfl
  have h87381 : (17 : ZMod 174763) ^ (87381 : ℕ) = 174762 := calc
    _ = (17 : ZMod 174763) ^ (43690 + 43690 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 43690 * (17 : ZMod 174763) ^ 43690 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h43690] <;> rfl
  exact h87381

private theorem mod_174763_58254 : (17 : ZMod 174763) ^ (58254 : ℕ) = 91079 := by
  have h1 : (17 : ZMod 174763) ^ (1 : ℕ) = 17 := rfl
  have h3 : (17 : ZMod 174763) ^ (3 : ℕ) = 4913 := calc
    _ = (17 : ZMod 174763) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 1 * (17 : ZMod 174763) ^ 1 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h7 : (17 : ZMod 174763) ^ (7 : ℕ) = 169912 := calc
    _ = (17 : ZMod 174763) ^ (3 + 3 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 3 * (17 : ZMod 174763) ^ 3 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h14 : (17 : ZMod 174763) ^ (14 : ℕ) = 113959 := calc
    _ = (17 : ZMod 174763) ^ (7 + 7 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 7 * (17 : ZMod 174763) ^ 7 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7] <;> rfl
  have h28 : (17 : ZMod 174763) ^ (28 : ℕ) = 15151 := calc
    _ = (17 : ZMod 174763) ^ (14 + 14 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 14 * (17 : ZMod 174763) ^ 14 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h14] <;> rfl
  have h56 : (17 : ZMod 174763) ^ (56 : ℕ) = 88982 := calc
    _ = (17 : ZMod 174763) ^ (28 + 28 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 28 * (17 : ZMod 174763) ^ 28 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h28] <;> rfl
  have h113 : (17 : ZMod 174763) ^ (113 : ℕ) = 74908 := calc
    _ = (17 : ZMod 174763) ^ (56 + 56 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 56 * (17 : ZMod 174763) ^ 56 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h56] <;> rfl
  have h227 : (17 : ZMod 174763) ^ (227 : ℕ) = 5124 := calc
    _ = (17 : ZMod 174763) ^ (113 + 113 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 113 * (17 : ZMod 174763) ^ 113 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h113] <;> rfl
  have h455 : (17 : ZMod 174763) ^ (455 : ℕ) = 171453 := calc
    _ = (17 : ZMod 174763) ^ (227 + 227 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 227 * (17 : ZMod 174763) ^ 227 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h227] <;> rfl
  have h910 : (17 : ZMod 174763) ^ (910 : ℕ) = 120794 := calc
    _ = (17 : ZMod 174763) ^ (455 + 455 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 455 * (17 : ZMod 174763) ^ 455 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h455] <;> rfl
  have h1820 : (17 : ZMod 174763) ^ (1820 : ℕ) = 52803 := calc
    _ = (17 : ZMod 174763) ^ (910 + 910 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 910 * (17 : ZMod 174763) ^ 910 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h910] <;> rfl
  have h3640 : (17 : ZMod 174763) ^ (3640 : ℕ) = 162670 := calc
    _ = (17 : ZMod 174763) ^ (1820 + 1820 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 1820 * (17 : ZMod 174763) ^ 1820 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1820] <;> rfl
  have h7281 : (17 : ZMod 174763) ^ (7281 : ℕ) = 87358 := calc
    _ = (17 : ZMod 174763) ^ (3640 + 3640 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 3640 * (17 : ZMod 174763) ^ 3640 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3640] <;> rfl
  have h14563 : (17 : ZMod 174763) ^ (14563 : ℕ) = 53079 := calc
    _ = (17 : ZMod 174763) ^ (7281 + 7281 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 7281 * (17 : ZMod 174763) ^ 7281 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7281] <;> rfl
  have h29127 : (17 : ZMod 174763) ^ (29127 : ℕ) = 91080 := calc
    _ = (17 : ZMod 174763) ^ (14563 + 14563 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 14563 * (17 : ZMod 174763) ^ 14563 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h14563] <;> rfl
  have h58254 : (17 : ZMod 174763) ^ (58254 : ℕ) = 91079 := calc
    _ = (17 : ZMod 174763) ^ (29127 + 29127 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 29127 * (17 : ZMod 174763) ^ 29127 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h29127] <;> rfl
  exact h58254

private theorem mod_174763_24966 : (17 : ZMod 174763) ^ (24966 : ℕ) = 101386 := by
  have h1 : (17 : ZMod 174763) ^ (1 : ℕ) = 17 := rfl
  have h3 : (17 : ZMod 174763) ^ (3 : ℕ) = 4913 := calc
    _ = (17 : ZMod 174763) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 1 * (17 : ZMod 174763) ^ 1 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h6 : (17 : ZMod 174763) ^ (6 : ℕ) = 20275 := calc
    _ = (17 : ZMod 174763) ^ (3 + 3 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 3 * (17 : ZMod 174763) ^ 3 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h12 : (17 : ZMod 174763) ^ (12 : ℕ) = 33049 := calc
    _ = (17 : ZMod 174763) ^ (6 + 6 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 6 * (17 : ZMod 174763) ^ 6 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h6] <;> rfl
  have h24 : (17 : ZMod 174763) ^ (24 : ℕ) = 142414 := calc
    _ = (17 : ZMod 174763) ^ (12 + 12 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 12 * (17 : ZMod 174763) ^ 12 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h12] <;> rfl
  have h48 : (17 : ZMod 174763) ^ (48 : ℕ) = 151720 := calc
    _ = (17 : ZMod 174763) ^ (24 + 24 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 24 * (17 : ZMod 174763) ^ 24 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h24] <;> rfl
  have h97 : (17 : ZMod 174763) ^ (97 : ℕ) = 148483 := calc
    _ = (17 : ZMod 174763) ^ (48 + 48 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 48 * (17 : ZMod 174763) ^ 48 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h48] <;> rfl
  have h195 : (17 : ZMod 174763) ^ (195 : ℕ) = 99697 := calc
    _ = (17 : ZMod 174763) ^ (97 + 97 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 97 * (17 : ZMod 174763) ^ 97 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h97] <;> rfl
  have h390 : (17 : ZMod 174763) ^ (390 : ℕ) = 20947 := calc
    _ = (17 : ZMod 174763) ^ (195 + 195 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 195 * (17 : ZMod 174763) ^ 195 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h195] <;> rfl
  have h780 : (17 : ZMod 174763) ^ (780 : ℕ) = 121679 := calc
    _ = (17 : ZMod 174763) ^ (390 + 390 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 390 * (17 : ZMod 174763) ^ 390 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h390] <;> rfl
  have h1560 : (17 : ZMod 174763) ^ (1560 : ℕ) = 32444 := calc
    _ = (17 : ZMod 174763) ^ (780 + 780 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 780 * (17 : ZMod 174763) ^ 780 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h780] <;> rfl
  have h3120 : (17 : ZMod 174763) ^ (3120 : ℕ) = 15587 := calc
    _ = (17 : ZMod 174763) ^ (1560 + 1560 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 1560 * (17 : ZMod 174763) ^ 1560 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1560] <;> rfl
  have h6241 : (17 : ZMod 174763) ^ (6241 : ℕ) = 53694 := calc
    _ = (17 : ZMod 174763) ^ (3120 + 3120 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 3120 * (17 : ZMod 174763) ^ 3120 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3120] <;> rfl
  have h12483 : (17 : ZMod 174763) ^ (12483 : ℕ) = 16751 := calc
    _ = (17 : ZMod 174763) ^ (6241 + 6241 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 6241 * (17 : ZMod 174763) ^ 6241 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h6241] <;> rfl
  have h24966 : (17 : ZMod 174763) ^ (24966 : ℕ) = 101386 := calc
    _ = (17 : ZMod 174763) ^ (12483 + 12483 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 12483 * (17 : ZMod 174763) ^ 12483 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h12483] <;> rfl
  exact h24966

private theorem mod_174763_9198 : (17 : ZMod 174763) ^ (9198 : ℕ) = 174755 := by
  have h1 : (17 : ZMod 174763) ^ (1 : ℕ) = 17 := rfl
  have h2 : (17 : ZMod 174763) ^ (2 : ℕ) = 289 := calc
    _ = (17 : ZMod 174763) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 1 * (17 : ZMod 174763) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h4 : (17 : ZMod 174763) ^ (4 : ℕ) = 83521 := calc
    _ = (17 : ZMod 174763) ^ (2 + 2 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 2 * (17 : ZMod 174763) ^ 2 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h8 : (17 : ZMod 174763) ^ (8 : ℕ) = 92296 := calc
    _ = (17 : ZMod 174763) ^ (4 + 4 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 4 * (17 : ZMod 174763) ^ 4 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4] <;> rfl
  have h17 : (17 : ZMod 174763) ^ (17 : ℕ) = 114678 := calc
    _ = (17 : ZMod 174763) ^ (8 + 8 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 8 * (17 : ZMod 174763) ^ 8 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8] <;> rfl
  have h35 : (17 : ZMod 174763) ^ (35 : ℕ) = 77722 := calc
    _ = (17 : ZMod 174763) ^ (17 + 17 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 17 * (17 : ZMod 174763) ^ 17 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h17] <;> rfl
  have h71 : (17 : ZMod 174763) ^ (71 : ℕ) = 95687 := calc
    _ = (17 : ZMod 174763) ^ (35 + 35 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 35 * (17 : ZMod 174763) ^ 35 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h35] <;> rfl
  have h143 : (17 : ZMod 174763) ^ (143 : ℕ) = 66575 := calc
    _ = (17 : ZMod 174763) ^ (71 + 71 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 71 * (17 : ZMod 174763) ^ 71 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h71] <;> rfl
  have h287 : (17 : ZMod 174763) ^ (287 : ℕ) = 76516 := calc
    _ = (17 : ZMod 174763) ^ (143 + 143 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 143 * (17 : ZMod 174763) ^ 143 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h143] <;> rfl
  have h574 : (17 : ZMod 174763) ^ (574 : ℕ) = 137756 := calc
    _ = (17 : ZMod 174763) ^ (287 + 287 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 287 * (17 : ZMod 174763) ^ 287 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h287] <;> rfl
  have h1149 : (17 : ZMod 174763) ^ (1149 : ℕ) = 54736 := calc
    _ = (17 : ZMod 174763) ^ (574 + 574 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 574 * (17 : ZMod 174763) ^ 574 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h574] <;> rfl
  have h2299 : (17 : ZMod 174763) ^ (2299 : ℕ) = 100401 := calc
    _ = (17 : ZMod 174763) ^ (1149 + 1149 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 1149 * (17 : ZMod 174763) ^ 1149 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1149] <;> rfl
  have h4599 : (17 : ZMod 174763) ^ (4599 : ℕ) = 2048 := calc
    _ = (17 : ZMod 174763) ^ (2299 + 2299 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 2299 * (17 : ZMod 174763) ^ 2299 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2299] <;> rfl
  have h9198 : (17 : ZMod 174763) ^ (9198 : ℕ) = 174755 := calc
    _ = (17 : ZMod 174763) ^ (4599 + 4599 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 4599 * (17 : ZMod 174763) ^ 4599 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4599] <;> rfl
  exact h9198

private theorem mod_174763_2394 : (17 : ZMod 174763) ^ (2394 : ℕ) = 119245 := by
  have h1 : (17 : ZMod 174763) ^ (1 : ℕ) = 17 := rfl
  have h2 : (17 : ZMod 174763) ^ (2 : ℕ) = 289 := calc
    _ = (17 : ZMod 174763) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 1 * (17 : ZMod 174763) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h4 : (17 : ZMod 174763) ^ (4 : ℕ) = 83521 := calc
    _ = (17 : ZMod 174763) ^ (2 + 2 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 2 * (17 : ZMod 174763) ^ 2 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h9 : (17 : ZMod 174763) ^ (9 : ℕ) = 170928 := calc
    _ = (17 : ZMod 174763) ^ (4 + 4 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 4 * (17 : ZMod 174763) ^ 4 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4] <;> rfl
  have h18 : (17 : ZMod 174763) ^ (18 : ℕ) = 27133 := calc
    _ = (17 : ZMod 174763) ^ (9 + 9 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 9 * (17 : ZMod 174763) ^ 9 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h9] <;> rfl
  have h37 : (17 : ZMod 174763) ^ (37 : ℕ) = 91994 := calc
    _ = (17 : ZMod 174763) ^ (18 + 18 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 18 * (17 : ZMod 174763) ^ 18 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h18] <;> rfl
  have h74 : (17 : ZMod 174763) ^ (74 : ℕ) = 172524 := calc
    _ = (17 : ZMod 174763) ^ (37 + 37 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 37 * (17 : ZMod 174763) ^ 37 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h37] <;> rfl
  have h149 : (17 : ZMod 174763) ^ (149 : ℕ) = 113476 := calc
    _ = (17 : ZMod 174763) ^ (74 + 74 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 74 * (17 : ZMod 174763) ^ 74 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h74] <;> rfl
  have h299 : (17 : ZMod 174763) ^ (299 : ℕ) = 131437 := calc
    _ = (17 : ZMod 174763) ^ (149 + 149 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 149 * (17 : ZMod 174763) ^ 149 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h149] <;> rfl
  have h598 : (17 : ZMod 174763) ^ (598 : ℕ) = 12893 := calc
    _ = (17 : ZMod 174763) ^ (299 + 299 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 299 * (17 : ZMod 174763) ^ 299 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h299] <;> rfl
  have h1197 : (17 : ZMod 174763) ^ (1197 : ℕ) = 157686 := calc
    _ = (17 : ZMod 174763) ^ (598 + 598 + 1 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 598 * (17 : ZMod 174763) ^ 598 * (17 : ZMod 174763) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h598] <;> rfl
  have h2394 : (17 : ZMod 174763) ^ (2394 : ℕ) = 119245 := calc
    _ = (17 : ZMod 174763) ^ (1197 + 1197 : ℕ) := congrArg (fun e : ℕ => (17 : ZMod 174763) ^ e) (by rfl)
    _ = (17 : ZMod 174763) ^ 1197 * (17 : ZMod 174763) ^ 1197 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1197] <;> rfl
  exact h2394

private theorem prime174763 : Nat.Prime 174763 := by
  apply lucas_primality 174763 (17 : ZMod 174763)
  · exact mod_174763_174762
  · intro q hprime hdvd
    change q ∣ 174762 at hdvd
    rw [show (174762 : ℕ) = 2 * 3 * 3 * 7 * 19 * 73 by rfl] at hdvd
    simp only [hprime.dvd_mul, Nat.prime_dvd_prime_iff_eq hprime prime2, Nat.prime_dvd_prime_iff_eq hprime prime3, Nat.prime_dvd_prime_iff_eq hprime prime7, Nat.prime_dvd_prime_iff_eq hprime prime19, Nat.prime_dvd_prime_iff_eq hprime prime73] at hdvd
    rcases hdvd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
    · change (17 : ZMod 174763) ^ (87381 : ℕ) ≠ 1
      rw [mod_174763_87381]
      decide +kernel
    · change (17 : ZMod 174763) ^ (58254 : ℕ) ≠ 1
      rw [mod_174763_58254]
      decide +kernel
    · change (17 : ZMod 174763) ^ (58254 : ℕ) ≠ 1
      rw [mod_174763_58254]
      decide +kernel
    · change (17 : ZMod 174763) ^ (24966 : ℕ) ≠ 1
      rw [mod_174763_24966]
      decide +kernel
    · change (17 : ZMod 174763) ^ (9198 : ℕ) ≠ 1
      rw [mod_174763_9198]
      decide +kernel
    · change (17 : ZMod 174763) ^ (2394 : ℕ) ≠ 1
      rw [mod_174763_2394]
      decide +kernel

private theorem wPrime19 : Nat.Prime ((2 ^ 19 + 1) / 3) := by
  change Nat.Prime 174763
  exact prime174763

private theorem prime23 : Nat.Prime 23 := by norm_num

private theorem prime89 : Nat.Prime 89 := by norm_num

private theorem mod_2796203_2796202 : (5 : ZMod 2796203) ^ (2796202 : ℕ) = 1 := by
  have h1 : (5 : ZMod 2796203) ^ (1 : ℕ) = 5 := rfl
  have h2 : (5 : ZMod 2796203) ^ (2 : ℕ) = 25 := calc
    _ = (5 : ZMod 2796203) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 1 * (5 : ZMod 2796203) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h5 : (5 : ZMod 2796203) ^ (5 : ℕ) = 3125 := calc
    _ = (5 : ZMod 2796203) ^ (2 + 2 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 2 * (5 : ZMod 2796203) ^ 2 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h10 : (5 : ZMod 2796203) ^ (10 : ℕ) = 1377016 := calc
    _ = (5 : ZMod 2796203) ^ (5 + 5 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 5 * (5 : ZMod 2796203) ^ 5 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5] <;> rfl
  have h21 : (5 : ZMod 2796203) ^ (21 : ℕ) = 709217 := calc
    _ = (5 : ZMod 2796203) ^ (10 + 10 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 10 * (5 : ZMod 2796203) ^ 10 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10] <;> rfl
  have h42 : (5 : ZMod 2796203) ^ (42 : ℕ) = 2165043 := calc
    _ = (5 : ZMod 2796203) ^ (21 + 21 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 21 * (5 : ZMod 2796203) ^ 21 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21] <;> rfl
  have h85 : (5 : ZMod 2796203) ^ (85 : ℕ) = 1037416 := calc
    _ = (5 : ZMod 2796203) ^ (42 + 42 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 42 * (5 : ZMod 2796203) ^ 42 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h42] <;> rfl
  have h170 : (5 : ZMod 2796203) ^ (170 : ℕ) = 1384386 := calc
    _ = (5 : ZMod 2796203) ^ (85 + 85 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 85 * (5 : ZMod 2796203) ^ 85 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h85] <;> rfl
  have h341 : (5 : ZMod 2796203) ^ (341 : ℕ) = 1749544 := calc
    _ = (5 : ZMod 2796203) ^ (170 + 170 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 170 * (5 : ZMod 2796203) ^ 170 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h170] <;> rfl
  have h682 : (5 : ZMod 2796203) ^ (682 : ℕ) = 1447144 := calc
    _ = (5 : ZMod 2796203) ^ (341 + 341 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 341 * (5 : ZMod 2796203) ^ 341 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h341] <;> rfl
  have h1365 : (5 : ZMod 2796203) ^ (1365 : ℕ) = 63979 := calc
    _ = (5 : ZMod 2796203) ^ (682 + 682 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 682 * (5 : ZMod 2796203) ^ 682 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h682] <;> rfl
  have h2730 : (5 : ZMod 2796203) ^ (2730 : ℕ) = 2467452 := calc
    _ = (5 : ZMod 2796203) ^ (1365 + 1365 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 1365 * (5 : ZMod 2796203) ^ 1365 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1365] <;> rfl
  have h5461 : (5 : ZMod 2796203) ^ (5461 : ℕ) = 296834 := calc
    _ = (5 : ZMod 2796203) ^ (2730 + 2730 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 2730 * (5 : ZMod 2796203) ^ 2730 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2730] <;> rfl
  have h10922 : (5 : ZMod 2796203) ^ (10922 : ℕ) = 2067026 := calc
    _ = (5 : ZMod 2796203) ^ (5461 + 5461 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 5461 * (5 : ZMod 2796203) ^ 5461 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5461] <;> rfl
  have h21845 : (5 : ZMod 2796203) ^ (21845 : ℕ) = 2688192 := calc
    _ = (5 : ZMod 2796203) ^ (10922 + 10922 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 10922 * (5 : ZMod 2796203) ^ 10922 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10922] <;> rfl
  have h43690 : (5 : ZMod 2796203) ^ (43690 : ℕ) = 617205 := calc
    _ = (5 : ZMod 2796203) ^ (21845 + 21845 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 21845 * (5 : ZMod 2796203) ^ 21845 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21845] <;> rfl
  have h87381 : (5 : ZMod 2796203) ^ (87381 : ℕ) = 889194 := calc
    _ = (5 : ZMod 2796203) ^ (43690 + 43690 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 43690 * (5 : ZMod 2796203) ^ 43690 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h43690] <;> rfl
  have h174762 : (5 : ZMod 2796203) ^ (174762 : ℕ) = 424544 := calc
    _ = (5 : ZMod 2796203) ^ (87381 + 87381 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 87381 * (5 : ZMod 2796203) ^ 87381 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h87381] <;> rfl
  have h349525 : (5 : ZMod 2796203) ^ (349525 : ℕ) = 2571013 := calc
    _ = (5 : ZMod 2796203) ^ (174762 + 174762 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 174762 * (5 : ZMod 2796203) ^ 174762 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h174762] <;> rfl
  have h699050 : (5 : ZMod 2796203) ^ (699050 : ℕ) = 1394695 := calc
    _ = (5 : ZMod 2796203) ^ (349525 + 349525 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 349525 * (5 : ZMod 2796203) ^ 349525 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h349525] <;> rfl
  have h1398101 : (5 : ZMod 2796203) ^ (1398101 : ℕ) = 2796202 := calc
    _ = (5 : ZMod 2796203) ^ (699050 + 699050 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 699050 * (5 : ZMod 2796203) ^ 699050 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h699050] <;> rfl
  have h2796202 : (5 : ZMod 2796203) ^ (2796202 : ℕ) = 1 := calc
    _ = (5 : ZMod 2796203) ^ (1398101 + 1398101 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 1398101 * (5 : ZMod 2796203) ^ 1398101 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1398101] <;> rfl
  exact h2796202

private theorem mod_2796203_1398101 : (5 : ZMod 2796203) ^ (1398101 : ℕ) = 2796202 := by
  have h1 : (5 : ZMod 2796203) ^ (1 : ℕ) = 5 := rfl
  have h2 : (5 : ZMod 2796203) ^ (2 : ℕ) = 25 := calc
    _ = (5 : ZMod 2796203) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 1 * (5 : ZMod 2796203) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h5 : (5 : ZMod 2796203) ^ (5 : ℕ) = 3125 := calc
    _ = (5 : ZMod 2796203) ^ (2 + 2 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 2 * (5 : ZMod 2796203) ^ 2 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h10 : (5 : ZMod 2796203) ^ (10 : ℕ) = 1377016 := calc
    _ = (5 : ZMod 2796203) ^ (5 + 5 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 5 * (5 : ZMod 2796203) ^ 5 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5] <;> rfl
  have h21 : (5 : ZMod 2796203) ^ (21 : ℕ) = 709217 := calc
    _ = (5 : ZMod 2796203) ^ (10 + 10 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 10 * (5 : ZMod 2796203) ^ 10 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10] <;> rfl
  have h42 : (5 : ZMod 2796203) ^ (42 : ℕ) = 2165043 := calc
    _ = (5 : ZMod 2796203) ^ (21 + 21 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 21 * (5 : ZMod 2796203) ^ 21 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21] <;> rfl
  have h85 : (5 : ZMod 2796203) ^ (85 : ℕ) = 1037416 := calc
    _ = (5 : ZMod 2796203) ^ (42 + 42 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 42 * (5 : ZMod 2796203) ^ 42 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h42] <;> rfl
  have h170 : (5 : ZMod 2796203) ^ (170 : ℕ) = 1384386 := calc
    _ = (5 : ZMod 2796203) ^ (85 + 85 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 85 * (5 : ZMod 2796203) ^ 85 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h85] <;> rfl
  have h341 : (5 : ZMod 2796203) ^ (341 : ℕ) = 1749544 := calc
    _ = (5 : ZMod 2796203) ^ (170 + 170 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 170 * (5 : ZMod 2796203) ^ 170 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h170] <;> rfl
  have h682 : (5 : ZMod 2796203) ^ (682 : ℕ) = 1447144 := calc
    _ = (5 : ZMod 2796203) ^ (341 + 341 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 341 * (5 : ZMod 2796203) ^ 341 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h341] <;> rfl
  have h1365 : (5 : ZMod 2796203) ^ (1365 : ℕ) = 63979 := calc
    _ = (5 : ZMod 2796203) ^ (682 + 682 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 682 * (5 : ZMod 2796203) ^ 682 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h682] <;> rfl
  have h2730 : (5 : ZMod 2796203) ^ (2730 : ℕ) = 2467452 := calc
    _ = (5 : ZMod 2796203) ^ (1365 + 1365 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 1365 * (5 : ZMod 2796203) ^ 1365 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1365] <;> rfl
  have h5461 : (5 : ZMod 2796203) ^ (5461 : ℕ) = 296834 := calc
    _ = (5 : ZMod 2796203) ^ (2730 + 2730 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 2730 * (5 : ZMod 2796203) ^ 2730 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2730] <;> rfl
  have h10922 : (5 : ZMod 2796203) ^ (10922 : ℕ) = 2067026 := calc
    _ = (5 : ZMod 2796203) ^ (5461 + 5461 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 5461 * (5 : ZMod 2796203) ^ 5461 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5461] <;> rfl
  have h21845 : (5 : ZMod 2796203) ^ (21845 : ℕ) = 2688192 := calc
    _ = (5 : ZMod 2796203) ^ (10922 + 10922 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 10922 * (5 : ZMod 2796203) ^ 10922 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10922] <;> rfl
  have h43690 : (5 : ZMod 2796203) ^ (43690 : ℕ) = 617205 := calc
    _ = (5 : ZMod 2796203) ^ (21845 + 21845 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 21845 * (5 : ZMod 2796203) ^ 21845 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21845] <;> rfl
  have h87381 : (5 : ZMod 2796203) ^ (87381 : ℕ) = 889194 := calc
    _ = (5 : ZMod 2796203) ^ (43690 + 43690 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 43690 * (5 : ZMod 2796203) ^ 43690 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h43690] <;> rfl
  have h174762 : (5 : ZMod 2796203) ^ (174762 : ℕ) = 424544 := calc
    _ = (5 : ZMod 2796203) ^ (87381 + 87381 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 87381 * (5 : ZMod 2796203) ^ 87381 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h87381] <;> rfl
  have h349525 : (5 : ZMod 2796203) ^ (349525 : ℕ) = 2571013 := calc
    _ = (5 : ZMod 2796203) ^ (174762 + 174762 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 174762 * (5 : ZMod 2796203) ^ 174762 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h174762] <;> rfl
  have h699050 : (5 : ZMod 2796203) ^ (699050 : ℕ) = 1394695 := calc
    _ = (5 : ZMod 2796203) ^ (349525 + 349525 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 349525 * (5 : ZMod 2796203) ^ 349525 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h349525] <;> rfl
  have h1398101 : (5 : ZMod 2796203) ^ (1398101 : ℕ) = 2796202 := calc
    _ = (5 : ZMod 2796203) ^ (699050 + 699050 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 699050 * (5 : ZMod 2796203) ^ 699050 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h699050] <;> rfl
  exact h1398101

private theorem mod_2796203_121574 : (5 : ZMod 2796203) ^ (121574 : ℕ) = 2796195 := by
  have h1 : (5 : ZMod 2796203) ^ (1 : ℕ) = 5 := rfl
  have h3 : (5 : ZMod 2796203) ^ (3 : ℕ) = 125 := calc
    _ = (5 : ZMod 2796203) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 1 * (5 : ZMod 2796203) ^ 1 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h7 : (5 : ZMod 2796203) ^ (7 : ℕ) = 78125 := calc
    _ = (5 : ZMod 2796203) ^ (3 + 3 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 3 * (5 : ZMod 2796203) ^ 3 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h14 : (5 : ZMod 2796203) ^ (14 : ℕ) = 2200679 := calc
    _ = (5 : ZMod 2796203) ^ (7 + 7 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 7 * (5 : ZMod 2796203) ^ 7 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7] <;> rfl
  have h29 : (5 : ZMod 2796203) ^ (29 : ℕ) = 1282197 := calc
    _ = (5 : ZMod 2796203) ^ (14 + 14 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 14 * (5 : ZMod 2796203) ^ 14 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h14] <;> rfl
  have h59 : (5 : ZMod 2796203) ^ (59 : ℕ) = 2372389 := calc
    _ = (5 : ZMod 2796203) ^ (29 + 29 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 29 * (5 : ZMod 2796203) ^ 29 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h29] <;> rfl
  have h118 : (5 : ZMod 2796203) ^ (118 : ℕ) = 1410688 := calc
    _ = (5 : ZMod 2796203) ^ (59 + 59 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 59 * (5 : ZMod 2796203) ^ 59 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h59] <;> rfl
  have h237 : (5 : ZMod 2796203) ^ (237 : ℕ) = 1473513 := calc
    _ = (5 : ZMod 2796203) ^ (118 + 118 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 118 * (5 : ZMod 2796203) ^ 118 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h118] <;> rfl
  have h474 : (5 : ZMod 2796203) ^ (474 : ℕ) = 116481 := calc
    _ = (5 : ZMod 2796203) ^ (237 + 237 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 237 * (5 : ZMod 2796203) ^ 237 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h237] <;> rfl
  have h949 : (5 : ZMod 2796203) ^ (949 : ℕ) = 435822 := calc
    _ = (5 : ZMod 2796203) ^ (474 + 474 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 474 * (5 : ZMod 2796203) ^ 474 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h474] <;> rfl
  have h1899 : (5 : ZMod 2796203) ^ (1899 : ℕ) = 1691500 := calc
    _ = (5 : ZMod 2796203) ^ (949 + 949 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 949 * (5 : ZMod 2796203) ^ 949 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h949] <;> rfl
  have h3799 : (5 : ZMod 2796203) ^ (3799 : ℕ) = 162678 := calc
    _ = (5 : ZMod 2796203) ^ (1899 + 1899 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 1899 * (5 : ZMod 2796203) ^ 1899 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1899] <;> rfl
  have h7598 : (5 : ZMod 2796203) ^ (7598 : ℕ) = 866492 := calc
    _ = (5 : ZMod 2796203) ^ (3799 + 3799 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 3799 * (5 : ZMod 2796203) ^ 3799 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3799] <;> rfl
  have h15196 : (5 : ZMod 2796203) ^ (15196 : ℕ) = 2714737 := calc
    _ = (5 : ZMod 2796203) ^ (7598 + 7598 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 7598 * (5 : ZMod 2796203) ^ 7598 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7598] <;> rfl
  have h30393 : (5 : ZMod 2796203) ^ (30393 : ℕ) = 1004779 := calc
    _ = (5 : ZMod 2796203) ^ (15196 + 15196 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 15196 * (5 : ZMod 2796203) ^ 15196 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h15196] <;> rfl
  have h60787 : (5 : ZMod 2796203) ^ (60787 : ℕ) = 8192 := calc
    _ = (5 : ZMod 2796203) ^ (30393 + 30393 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 30393 * (5 : ZMod 2796203) ^ 30393 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h30393] <;> rfl
  have h121574 : (5 : ZMod 2796203) ^ (121574 : ℕ) = 2796195 := calc
    _ = (5 : ZMod 2796203) ^ (60787 + 60787 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 60787 * (5 : ZMod 2796203) ^ 60787 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h60787] <;> rfl
  exact h121574

private theorem mod_2796203_31418 : (5 : ZMod 2796203) ^ (31418 : ℕ) = 1573709 := by
  have h1 : (5 : ZMod 2796203) ^ (1 : ℕ) = 5 := rfl
  have h3 : (5 : ZMod 2796203) ^ (3 : ℕ) = 125 := calc
    _ = (5 : ZMod 2796203) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 1 * (5 : ZMod 2796203) ^ 1 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h7 : (5 : ZMod 2796203) ^ (7 : ℕ) = 78125 := calc
    _ = (5 : ZMod 2796203) ^ (3 + 3 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 3 * (5 : ZMod 2796203) ^ 3 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h15 : (5 : ZMod 2796203) ^ (15 : ℕ) = 2614786 := calc
    _ = (5 : ZMod 2796203) ^ (7 + 7 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 7 * (5 : ZMod 2796203) ^ 7 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7] <;> rfl
  have h30 : (5 : ZMod 2796203) ^ (30 : ℕ) = 818579 := calc
    _ = (5 : ZMod 2796203) ^ (15 + 15 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 15 * (5 : ZMod 2796203) ^ 15 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h15] <;> rfl
  have h61 : (5 : ZMod 2796203) ^ (61 : ℕ) = 589462 := calc
    _ = (5 : ZMod 2796203) ^ (30 + 30 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 30 * (5 : ZMod 2796203) ^ 30 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h30] <;> rfl
  have h122 : (5 : ZMod 2796203) ^ (122 : ℕ) = 876055 := calc
    _ = (5 : ZMod 2796203) ^ (61 + 61 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 61 * (5 : ZMod 2796203) ^ 61 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h61] <;> rfl
  have h245 : (5 : ZMod 2796203) ^ (245 : ℕ) = 1016684 := calc
    _ = (5 : ZMod 2796203) ^ (122 + 122 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 122 * (5 : ZMod 2796203) ^ 122 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h122] <;> rfl
  have h490 : (5 : ZMod 2796203) ^ (490 : ℕ) = 1954876 := calc
    _ = (5 : ZMod 2796203) ^ (245 + 245 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 245 * (5 : ZMod 2796203) ^ 245 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h245] <;> rfl
  have h981 : (5 : ZMod 2796203) ^ (981 : ℕ) = 1467545 := calc
    _ = (5 : ZMod 2796203) ^ (490 + 490 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 490 * (5 : ZMod 2796203) ^ 490 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h490] <;> rfl
  have h1963 : (5 : ZMod 2796203) ^ (1963 : ℕ) = 1039043 := calc
    _ = (5 : ZMod 2796203) ^ (981 + 981 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 981 * (5 : ZMod 2796203) ^ 981 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h981] <;> rfl
  have h3927 : (5 : ZMod 2796203) ^ (3927 : ℕ) = 1461166 := calc
    _ = (5 : ZMod 2796203) ^ (1963 + 1963 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 1963 * (5 : ZMod 2796203) ^ 1963 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1963] <;> rfl
  have h7854 : (5 : ZMod 2796203) ^ (7854 : ℕ) = 1629545 := calc
    _ = (5 : ZMod 2796203) ^ (3927 + 3927 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 3927 * (5 : ZMod 2796203) ^ 3927 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3927] <;> rfl
  have h15709 : (5 : ZMod 2796203) ^ (15709 : ℕ) = 2455563 := calc
    _ = (5 : ZMod 2796203) ^ (7854 + 7854 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 7854 * (5 : ZMod 2796203) ^ 7854 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7854] <;> rfl
  have h31418 : (5 : ZMod 2796203) ^ (31418 : ℕ) = 1573709 := calc
    _ = (5 : ZMod 2796203) ^ (15709 + 15709 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 15709 * (5 : ZMod 2796203) ^ 15709 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h15709] <;> rfl
  exact h31418

private theorem mod_2796203_4094 : (5 : ZMod 2796203) ^ (4094 : ℕ) = 534988 := by
  have h1 : (5 : ZMod 2796203) ^ (1 : ℕ) = 5 := rfl
  have h3 : (5 : ZMod 2796203) ^ (3 : ℕ) = 125 := calc
    _ = (5 : ZMod 2796203) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 1 * (5 : ZMod 2796203) ^ 1 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h7 : (5 : ZMod 2796203) ^ (7 : ℕ) = 78125 := calc
    _ = (5 : ZMod 2796203) ^ (3 + 3 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 3 * (5 : ZMod 2796203) ^ 3 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h15 : (5 : ZMod 2796203) ^ (15 : ℕ) = 2614786 := calc
    _ = (5 : ZMod 2796203) ^ (7 + 7 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 7 * (5 : ZMod 2796203) ^ 7 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7] <;> rfl
  have h31 : (5 : ZMod 2796203) ^ (31 : ℕ) = 1296692 := calc
    _ = (5 : ZMod 2796203) ^ (15 + 15 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 15 * (5 : ZMod 2796203) ^ 15 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h15] <;> rfl
  have h63 : (5 : ZMod 2796203) ^ (63 : ℕ) = 755535 := calc
    _ = (5 : ZMod 2796203) ^ (31 + 31 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 31 * (5 : ZMod 2796203) ^ 31 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h31] <;> rfl
  have h127 : (5 : ZMod 2796203) ^ (127 : ℕ) = 189138 := calc
    _ = (5 : ZMod 2796203) ^ (63 + 63 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 63 * (5 : ZMod 2796203) ^ 63 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h63] <;> rfl
  have h255 : (5 : ZMod 2796203) ^ (255 : ℕ) = 1197919 := calc
    _ = (5 : ZMod 2796203) ^ (127 + 127 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 127 * (5 : ZMod 2796203) ^ 127 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h127] <;> rfl
  have h511 : (5 : ZMod 2796203) ^ (511 : ℕ) = 1143414 := calc
    _ = (5 : ZMod 2796203) ^ (255 + 255 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 255 * (5 : ZMod 2796203) ^ 255 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h255] <;> rfl
  have h1023 : (5 : ZMod 2796203) ^ (1023 : ℕ) = 522565 := calc
    _ = (5 : ZMod 2796203) ^ (511 + 511 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 511 * (5 : ZMod 2796203) ^ 511 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h511] <;> rfl
  have h2047 : (5 : ZMod 2796203) ^ (2047 : ℕ) = 1748443 := calc
    _ = (5 : ZMod 2796203) ^ (1023 + 1023 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 1023 * (5 : ZMod 2796203) ^ 1023 * (5 : ZMod 2796203) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1023] <;> rfl
  have h4094 : (5 : ZMod 2796203) ^ (4094 : ℕ) = 534988 := calc
    _ = (5 : ZMod 2796203) ^ (2047 + 2047 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 2796203) ^ e) (by rfl)
    _ = (5 : ZMod 2796203) ^ 2047 * (5 : ZMod 2796203) ^ 2047 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2047] <;> rfl
  exact h4094

private theorem prime2796203 : Nat.Prime 2796203 := by
  apply lucas_primality 2796203 (5 : ZMod 2796203)
  · exact mod_2796203_2796202
  · intro q hprime hdvd
    change q ∣ 2796202 at hdvd
    rw [show (2796202 : ℕ) = 2 * 23 * 89 * 683 by rfl] at hdvd
    simp only [hprime.dvd_mul, Nat.prime_dvd_prime_iff_eq hprime prime2, Nat.prime_dvd_prime_iff_eq hprime prime23, Nat.prime_dvd_prime_iff_eq hprime prime89, Nat.prime_dvd_prime_iff_eq hprime prime683] at hdvd
    rcases hdvd with (((rfl | rfl) | rfl) | rfl)
    · change (5 : ZMod 2796203) ^ (1398101 : ℕ) ≠ 1
      rw [mod_2796203_1398101]
      decide +kernel
    · change (5 : ZMod 2796203) ^ (121574 : ℕ) ≠ 1
      rw [mod_2796203_121574]
      decide +kernel
    · change (5 : ZMod 2796203) ^ (31418 : ℕ) ≠ 1
      rw [mod_2796203_31418]
      decide +kernel
    · change (5 : ZMod 2796203) ^ (4094 : ℕ) ≠ 1
      rw [mod_2796203_4094]
      decide +kernel

private theorem wPrime23 : Nat.Prime ((2 ^ 23 + 1) / 3) := by
  change Nat.Prime 2796203
  exact prime2796203

private theorem wPrime29 : ¬ Nat.Prime ((2 ^ 29 + 1) / 3) := by
  change ¬ Nat.Prime 178956971
  exact Nat.not_prime_of_dvd_of_lt (m := 59) (by norm_num) (by norm_num) (by norm_num)

private theorem prime31 : Nat.Prime 31 := by norm_num

private theorem prime151 : Nat.Prime 151 := by norm_num

private theorem prime331 : Nat.Prime 331 := by norm_num

private theorem mod_715827883_715827882 : (5 : ZMod 715827883) ^ (715827882 : ℕ) = 1 := by
  have h1 : (5 : ZMod 715827883) ^ (1 : ℕ) = 5 := rfl
  have h2 : (5 : ZMod 715827883) ^ (2 : ℕ) = 25 := calc
    _ = (5 : ZMod 715827883) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1 * (5 : ZMod 715827883) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h5 : (5 : ZMod 715827883) ^ (5 : ℕ) = 3125 := calc
    _ = (5 : ZMod 715827883) ^ (2 + 2 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 2 * (5 : ZMod 715827883) ^ 2 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h10 : (5 : ZMod 715827883) ^ (10 : ℕ) = 9765625 := calc
    _ = (5 : ZMod 715827883) ^ (5 + 5 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 5 * (5 : ZMod 715827883) ^ 5 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5] <;> rfl
  have h21 : (5 : ZMod 715827883) ^ (21 : ℕ) = 583016686 := calc
    _ = (5 : ZMod 715827883) ^ (10 + 10 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 10 * (5 : ZMod 715827883) ^ 10 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10] <;> rfl
  have h42 : (5 : ZMod 715827883) ^ (42 : ℕ) = 399321955 := calc
    _ = (5 : ZMod 715827883) ^ (21 + 21 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 21 * (5 : ZMod 715827883) ^ 21 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21] <;> rfl
  have h85 : (5 : ZMod 715827883) ^ (85 : ℕ) = 437493201 := calc
    _ = (5 : ZMod 715827883) ^ (42 + 42 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 42 * (5 : ZMod 715827883) ^ 42 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h42] <;> rfl
  have h170 : (5 : ZMod 715827883) ^ (170 : ℕ) = 307584728 := calc
    _ = (5 : ZMod 715827883) ^ (85 + 85 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 85 * (5 : ZMod 715827883) ^ 85 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h85] <;> rfl
  have h341 : (5 : ZMod 715827883) ^ (341 : ℕ) = 376057818 := calc
    _ = (5 : ZMod 715827883) ^ (170 + 170 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 170 * (5 : ZMod 715827883) ^ 170 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h170] <;> rfl
  have h682 : (5 : ZMod 715827883) ^ (682 : ℕ) = 495775002 := calc
    _ = (5 : ZMod 715827883) ^ (341 + 341 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 341 * (5 : ZMod 715827883) ^ 341 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h341] <;> rfl
  have h1365 : (5 : ZMod 715827883) ^ (1365 : ℕ) = 392611217 := calc
    _ = (5 : ZMod 715827883) ^ (682 + 682 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 682 * (5 : ZMod 715827883) ^ 682 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h682] <;> rfl
  have h2730 : (5 : ZMod 715827883) ^ (2730 : ℕ) = 297613981 := calc
    _ = (5 : ZMod 715827883) ^ (1365 + 1365 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1365 * (5 : ZMod 715827883) ^ 1365 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1365] <;> rfl
  have h5461 : (5 : ZMod 715827883) ^ (5461 : ℕ) = 155066926 := calc
    _ = (5 : ZMod 715827883) ^ (2730 + 2730 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 2730 * (5 : ZMod 715827883) ^ 2730 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2730] <;> rfl
  have h10922 : (5 : ZMod 715827883) ^ (10922 : ℕ) = 595770018 := calc
    _ = (5 : ZMod 715827883) ^ (5461 + 5461 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 5461 * (5 : ZMod 715827883) ^ 5461 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5461] <;> rfl
  have h21845 : (5 : ZMod 715827883) ^ (21845 : ℕ) = 118115330 := calc
    _ = (5 : ZMod 715827883) ^ (10922 + 10922 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 10922 * (5 : ZMod 715827883) ^ 10922 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10922] <;> rfl
  have h43690 : (5 : ZMod 715827883) ^ (43690 : ℕ) = 576065248 := calc
    _ = (5 : ZMod 715827883) ^ (21845 + 21845 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 21845 * (5 : ZMod 715827883) ^ 21845 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21845] <;> rfl
  have h87381 : (5 : ZMod 715827883) ^ (87381 : ℕ) = 605679751 := calc
    _ = (5 : ZMod 715827883) ^ (43690 + 43690 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 43690 * (5 : ZMod 715827883) ^ 43690 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h43690] <;> rfl
  have h174762 : (5 : ZMod 715827883) ^ (174762 : ℕ) = 528621561 := calc
    _ = (5 : ZMod 715827883) ^ (87381 + 87381 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 87381 * (5 : ZMod 715827883) ^ 87381 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h87381] <;> rfl
  have h349525 : (5 : ZMod 715827883) ^ (349525 : ℕ) = 620288879 := calc
    _ = (5 : ZMod 715827883) ^ (174762 + 174762 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 174762 * (5 : ZMod 715827883) ^ 174762 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h174762] <;> rfl
  have h699050 : (5 : ZMod 715827883) ^ (699050 : ℕ) = 276380383 := calc
    _ = (5 : ZMod 715827883) ^ (349525 + 349525 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 349525 * (5 : ZMod 715827883) ^ 349525 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h349525] <;> rfl
  have h1398101 : (5 : ZMod 715827883) ^ (1398101 : ℕ) = 96987714 := calc
    _ = (5 : ZMod 715827883) ^ (699050 + 699050 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 699050 * (5 : ZMod 715827883) ^ 699050 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h699050] <;> rfl
  have h2796202 : (5 : ZMod 715827883) ^ (2796202 : ℕ) = 481682043 := calc
    _ = (5 : ZMod 715827883) ^ (1398101 + 1398101 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1398101 * (5 : ZMod 715827883) ^ 1398101 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1398101] <;> rfl
  have h5592405 : (5 : ZMod 715827883) ^ (5592405 : ℕ) = 457578444 := calc
    _ = (5 : ZMod 715827883) ^ (2796202 + 2796202 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 2796202 * (5 : ZMod 715827883) ^ 2796202 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2796202] <;> rfl
  have h11184810 : (5 : ZMod 715827883) ^ (11184810 : ℕ) = 133599780 := calc
    _ = (5 : ZMod 715827883) ^ (5592405 + 5592405 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 5592405 * (5 : ZMod 715827883) ^ 5592405 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5592405] <;> rfl
  have h22369621 : (5 : ZMod 715827883) ^ (22369621 : ℕ) = 502046678 := calc
    _ = (5 : ZMod 715827883) ^ (11184810 + 11184810 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 11184810 * (5 : ZMod 715827883) ^ 11184810 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h11184810] <;> rfl
  have h44739242 : (5 : ZMod 715827883) ^ (44739242 : ℕ) = 190617865 := calc
    _ = (5 : ZMod 715827883) ^ (22369621 + 22369621 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 22369621 * (5 : ZMod 715827883) ^ 22369621 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h22369621] <;> rfl
  have h89478485 : (5 : ZMod 715827883) ^ (89478485 : ℕ) = 448260386 := calc
    _ = (5 : ZMod 715827883) ^ (44739242 + 44739242 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 44739242 * (5 : ZMod 715827883) ^ 44739242 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h44739242] <;> rfl
  have h178956970 : (5 : ZMod 715827883) ^ (178956970 : ℕ) = 89598352 := calc
    _ = (5 : ZMod 715827883) ^ (89478485 + 89478485 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 89478485 * (5 : ZMod 715827883) ^ 89478485 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h89478485] <;> rfl
  have h357913941 : (5 : ZMod 715827883) ^ (357913941 : ℕ) = 715827882 := calc
    _ = (5 : ZMod 715827883) ^ (178956970 + 178956970 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 178956970 * (5 : ZMod 715827883) ^ 178956970 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h178956970] <;> rfl
  have h715827882 : (5 : ZMod 715827883) ^ (715827882 : ℕ) = 1 := calc
    _ = (5 : ZMod 715827883) ^ (357913941 + 357913941 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 357913941 * (5 : ZMod 715827883) ^ 357913941 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h357913941] <;> rfl
  exact h715827882

private theorem mod_715827883_357913941 : (5 : ZMod 715827883) ^ (357913941 : ℕ) = 715827882 := by
  have h1 : (5 : ZMod 715827883) ^ (1 : ℕ) = 5 := rfl
  have h2 : (5 : ZMod 715827883) ^ (2 : ℕ) = 25 := calc
    _ = (5 : ZMod 715827883) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1 * (5 : ZMod 715827883) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h5 : (5 : ZMod 715827883) ^ (5 : ℕ) = 3125 := calc
    _ = (5 : ZMod 715827883) ^ (2 + 2 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 2 * (5 : ZMod 715827883) ^ 2 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h10 : (5 : ZMod 715827883) ^ (10 : ℕ) = 9765625 := calc
    _ = (5 : ZMod 715827883) ^ (5 + 5 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 5 * (5 : ZMod 715827883) ^ 5 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5] <;> rfl
  have h21 : (5 : ZMod 715827883) ^ (21 : ℕ) = 583016686 := calc
    _ = (5 : ZMod 715827883) ^ (10 + 10 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 10 * (5 : ZMod 715827883) ^ 10 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10] <;> rfl
  have h42 : (5 : ZMod 715827883) ^ (42 : ℕ) = 399321955 := calc
    _ = (5 : ZMod 715827883) ^ (21 + 21 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 21 * (5 : ZMod 715827883) ^ 21 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21] <;> rfl
  have h85 : (5 : ZMod 715827883) ^ (85 : ℕ) = 437493201 := calc
    _ = (5 : ZMod 715827883) ^ (42 + 42 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 42 * (5 : ZMod 715827883) ^ 42 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h42] <;> rfl
  have h170 : (5 : ZMod 715827883) ^ (170 : ℕ) = 307584728 := calc
    _ = (5 : ZMod 715827883) ^ (85 + 85 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 85 * (5 : ZMod 715827883) ^ 85 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h85] <;> rfl
  have h341 : (5 : ZMod 715827883) ^ (341 : ℕ) = 376057818 := calc
    _ = (5 : ZMod 715827883) ^ (170 + 170 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 170 * (5 : ZMod 715827883) ^ 170 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h170] <;> rfl
  have h682 : (5 : ZMod 715827883) ^ (682 : ℕ) = 495775002 := calc
    _ = (5 : ZMod 715827883) ^ (341 + 341 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 341 * (5 : ZMod 715827883) ^ 341 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h341] <;> rfl
  have h1365 : (5 : ZMod 715827883) ^ (1365 : ℕ) = 392611217 := calc
    _ = (5 : ZMod 715827883) ^ (682 + 682 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 682 * (5 : ZMod 715827883) ^ 682 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h682] <;> rfl
  have h2730 : (5 : ZMod 715827883) ^ (2730 : ℕ) = 297613981 := calc
    _ = (5 : ZMod 715827883) ^ (1365 + 1365 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1365 * (5 : ZMod 715827883) ^ 1365 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1365] <;> rfl
  have h5461 : (5 : ZMod 715827883) ^ (5461 : ℕ) = 155066926 := calc
    _ = (5 : ZMod 715827883) ^ (2730 + 2730 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 2730 * (5 : ZMod 715827883) ^ 2730 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2730] <;> rfl
  have h10922 : (5 : ZMod 715827883) ^ (10922 : ℕ) = 595770018 := calc
    _ = (5 : ZMod 715827883) ^ (5461 + 5461 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 5461 * (5 : ZMod 715827883) ^ 5461 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5461] <;> rfl
  have h21845 : (5 : ZMod 715827883) ^ (21845 : ℕ) = 118115330 := calc
    _ = (5 : ZMod 715827883) ^ (10922 + 10922 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 10922 * (5 : ZMod 715827883) ^ 10922 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10922] <;> rfl
  have h43690 : (5 : ZMod 715827883) ^ (43690 : ℕ) = 576065248 := calc
    _ = (5 : ZMod 715827883) ^ (21845 + 21845 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 21845 * (5 : ZMod 715827883) ^ 21845 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21845] <;> rfl
  have h87381 : (5 : ZMod 715827883) ^ (87381 : ℕ) = 605679751 := calc
    _ = (5 : ZMod 715827883) ^ (43690 + 43690 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 43690 * (5 : ZMod 715827883) ^ 43690 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h43690] <;> rfl
  have h174762 : (5 : ZMod 715827883) ^ (174762 : ℕ) = 528621561 := calc
    _ = (5 : ZMod 715827883) ^ (87381 + 87381 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 87381 * (5 : ZMod 715827883) ^ 87381 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h87381] <;> rfl
  have h349525 : (5 : ZMod 715827883) ^ (349525 : ℕ) = 620288879 := calc
    _ = (5 : ZMod 715827883) ^ (174762 + 174762 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 174762 * (5 : ZMod 715827883) ^ 174762 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h174762] <;> rfl
  have h699050 : (5 : ZMod 715827883) ^ (699050 : ℕ) = 276380383 := calc
    _ = (5 : ZMod 715827883) ^ (349525 + 349525 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 349525 * (5 : ZMod 715827883) ^ 349525 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h349525] <;> rfl
  have h1398101 : (5 : ZMod 715827883) ^ (1398101 : ℕ) = 96987714 := calc
    _ = (5 : ZMod 715827883) ^ (699050 + 699050 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 699050 * (5 : ZMod 715827883) ^ 699050 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h699050] <;> rfl
  have h2796202 : (5 : ZMod 715827883) ^ (2796202 : ℕ) = 481682043 := calc
    _ = (5 : ZMod 715827883) ^ (1398101 + 1398101 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1398101 * (5 : ZMod 715827883) ^ 1398101 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1398101] <;> rfl
  have h5592405 : (5 : ZMod 715827883) ^ (5592405 : ℕ) = 457578444 := calc
    _ = (5 : ZMod 715827883) ^ (2796202 + 2796202 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 2796202 * (5 : ZMod 715827883) ^ 2796202 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2796202] <;> rfl
  have h11184810 : (5 : ZMod 715827883) ^ (11184810 : ℕ) = 133599780 := calc
    _ = (5 : ZMod 715827883) ^ (5592405 + 5592405 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 5592405 * (5 : ZMod 715827883) ^ 5592405 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5592405] <;> rfl
  have h22369621 : (5 : ZMod 715827883) ^ (22369621 : ℕ) = 502046678 := calc
    _ = (5 : ZMod 715827883) ^ (11184810 + 11184810 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 11184810 * (5 : ZMod 715827883) ^ 11184810 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h11184810] <;> rfl
  have h44739242 : (5 : ZMod 715827883) ^ (44739242 : ℕ) = 190617865 := calc
    _ = (5 : ZMod 715827883) ^ (22369621 + 22369621 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 22369621 * (5 : ZMod 715827883) ^ 22369621 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h22369621] <;> rfl
  have h89478485 : (5 : ZMod 715827883) ^ (89478485 : ℕ) = 448260386 := calc
    _ = (5 : ZMod 715827883) ^ (44739242 + 44739242 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 44739242 * (5 : ZMod 715827883) ^ 44739242 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h44739242] <;> rfl
  have h178956970 : (5 : ZMod 715827883) ^ (178956970 : ℕ) = 89598352 := calc
    _ = (5 : ZMod 715827883) ^ (89478485 + 89478485 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 89478485 * (5 : ZMod 715827883) ^ 89478485 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h89478485] <;> rfl
  have h357913941 : (5 : ZMod 715827883) ^ (357913941 : ℕ) = 715827882 := calc
    _ = (5 : ZMod 715827883) ^ (178956970 + 178956970 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 178956970 * (5 : ZMod 715827883) ^ 178956970 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h178956970] <;> rfl
  exact h357913941

private theorem mod_715827883_238609294 : (5 : ZMod 715827883) ^ (238609294 : ℕ) = 151888732 := by
  have h1 : (5 : ZMod 715827883) ^ (1 : ℕ) = 5 := rfl
  have h3 : (5 : ZMod 715827883) ^ (3 : ℕ) = 125 := calc
    _ = (5 : ZMod 715827883) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1 * (5 : ZMod 715827883) ^ 1 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h7 : (5 : ZMod 715827883) ^ (7 : ℕ) = 78125 := calc
    _ = (5 : ZMod 715827883) ^ (3 + 3 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 3 * (5 : ZMod 715827883) ^ 3 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h14 : (5 : ZMod 715827883) ^ (14 : ℕ) = 376892561 := calc
    _ = (5 : ZMod 715827883) ^ (7 + 7 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 7 * (5 : ZMod 715827883) ^ 7 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7] <;> rfl
  have h28 : (5 : ZMod 715827883) ^ (28 : ℕ) = 50398460 := calc
    _ = (5 : ZMod 715827883) ^ (14 + 14 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 14 * (5 : ZMod 715827883) ^ 14 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h14] <;> rfl
  have h56 : (5 : ZMod 715827883) ^ (56 : ℕ) = 480867965 := calc
    _ = (5 : ZMod 715827883) ^ (28 + 28 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 28 * (5 : ZMod 715827883) ^ 28 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h28] <;> rfl
  have h113 : (5 : ZMod 715827883) ^ (113 : ℕ) = 167441118 := calc
    _ = (5 : ZMod 715827883) ^ (56 + 56 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 56 * (5 : ZMod 715827883) ^ 56 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h56] <;> rfl
  have h227 : (5 : ZMod 715827883) ^ (227 : ℕ) = 494117165 := calc
    _ = (5 : ZMod 715827883) ^ (113 + 113 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 113 * (5 : ZMod 715827883) ^ 113 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h113] <;> rfl
  have h455 : (5 : ZMod 715827883) ^ (455 : ℕ) = 105828552 := calc
    _ = (5 : ZMod 715827883) ^ (227 + 227 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 227 * (5 : ZMod 715827883) ^ 227 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h227] <;> rfl
  have h910 : (5 : ZMod 715827883) ^ (910 : ℕ) = 422272379 := calc
    _ = (5 : ZMod 715827883) ^ (455 + 455 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 455 * (5 : ZMod 715827883) ^ 455 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h455] <;> rfl
  have h1820 : (5 : ZMod 715827883) ^ (1820 : ℕ) = 176265700 := calc
    _ = (5 : ZMod 715827883) ^ (910 + 910 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 910 * (5 : ZMod 715827883) ^ 910 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h910] <;> rfl
  have h3640 : (5 : ZMod 715827883) ^ (3640 : ℕ) = 415425825 := calc
    _ = (5 : ZMod 715827883) ^ (1820 + 1820 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1820 * (5 : ZMod 715827883) ^ 1820 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1820] <;> rfl
  have h7281 : (5 : ZMod 715827883) ^ (7281 : ℕ) = 215638844 := calc
    _ = (5 : ZMod 715827883) ^ (3640 + 3640 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 3640 * (5 : ZMod 715827883) ^ 3640 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3640] <;> rfl
  have h14563 : (5 : ZMod 715827883) ^ (14563 : ℕ) = 259781871 := calc
    _ = (5 : ZMod 715827883) ^ (7281 + 7281 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 7281 * (5 : ZMod 715827883) ^ 7281 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7281] <;> rfl
  have h29127 : (5 : ZMod 715827883) ^ (29127 : ℕ) = 324625171 := calc
    _ = (5 : ZMod 715827883) ^ (14563 + 14563 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 14563 * (5 : ZMod 715827883) ^ 14563 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h14563] <;> rfl
  have h58254 : (5 : ZMod 715827883) ^ (58254 : ℕ) = 55285310 := calc
    _ = (5 : ZMod 715827883) ^ (29127 + 29127 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 29127 * (5 : ZMod 715827883) ^ 29127 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h29127] <;> rfl
  have h116508 : (5 : ZMod 715827883) ^ (116508 : ℕ) = 700470444 := calc
    _ = (5 : ZMod 715827883) ^ (58254 + 58254 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 58254 * (5 : ZMod 715827883) ^ 58254 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h58254] <;> rfl
  have h233016 : (5 : ZMod 715827883) ^ (233016 : ℕ) = 677575764 := calc
    _ = (5 : ZMod 715827883) ^ (116508 + 116508 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 116508 * (5 : ZMod 715827883) ^ 116508 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h116508] <;> rfl
  have h466033 : (5 : ZMod 715827883) ^ (466033 : ℕ) = 582609890 := calc
    _ = (5 : ZMod 715827883) ^ (233016 + 233016 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 233016 * (5 : ZMod 715827883) ^ 233016 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h233016] <;> rfl
  have h932067 : (5 : ZMod 715827883) ^ (932067 : ℕ) = 25103211 := calc
    _ = (5 : ZMod 715827883) ^ (466033 + 466033 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 466033 * (5 : ZMod 715827883) ^ 466033 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h466033] <;> rfl
  have h1864135 : (5 : ZMod 715827883) ^ (1864135 : ℕ) = 714918803 := calc
    _ = (5 : ZMod 715827883) ^ (932067 + 932067 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 932067 * (5 : ZMod 715827883) ^ 932067 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h932067] <;> rfl
  have h3728270 : (5 : ZMod 715827883) ^ (3728270 : ℕ) = 361069418 := calc
    _ = (5 : ZMod 715827883) ^ (1864135 + 1864135 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1864135 * (5 : ZMod 715827883) ^ 1864135 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1864135] <;> rfl
  have h7456540 : (5 : ZMod 715827883) ^ (7456540 : ℕ) = 45046493 := calc
    _ = (5 : ZMod 715827883) ^ (3728270 + 3728270 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 3728270 * (5 : ZMod 715827883) ^ 3728270 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3728270] <;> rfl
  have h14913080 : (5 : ZMod 715827883) ^ (14913080 : ℕ) = 598543629 := calc
    _ = (5 : ZMod 715827883) ^ (7456540 + 7456540 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 7456540 * (5 : ZMod 715827883) ^ 7456540 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7456540] <;> rfl
  have h29826161 : (5 : ZMod 715827883) ^ (29826161 : ℕ) = 516632873 := calc
    _ = (5 : ZMod 715827883) ^ (14913080 + 14913080 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 14913080 * (5 : ZMod 715827883) ^ 14913080 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h14913080] <;> rfl
  have h59652323 : (5 : ZMod 715827883) ^ (59652323 : ℕ) = 334609794 := calc
    _ = (5 : ZMod 715827883) ^ (29826161 + 29826161 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 29826161 * (5 : ZMod 715827883) ^ 29826161 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h29826161] <;> rfl
  have h119304647 : (5 : ZMod 715827883) ^ (119304647 : ℕ) = 151888733 := calc
    _ = (5 : ZMod 715827883) ^ (59652323 + 59652323 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 59652323 * (5 : ZMod 715827883) ^ 59652323 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h59652323] <;> rfl
  have h238609294 : (5 : ZMod 715827883) ^ (238609294 : ℕ) = 151888732 := calc
    _ = (5 : ZMod 715827883) ^ (119304647 + 119304647 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 119304647 * (5 : ZMod 715827883) ^ 119304647 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h119304647] <;> rfl
  exact h238609294

private theorem mod_715827883_102261126 : (5 : ZMod 715827883) ^ (102261126 : ℕ) = 131416656 := by
  have h1 : (5 : ZMod 715827883) ^ (1 : ℕ) = 5 := rfl
  have h3 : (5 : ZMod 715827883) ^ (3 : ℕ) = 125 := calc
    _ = (5 : ZMod 715827883) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1 * (5 : ZMod 715827883) ^ 1 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h6 : (5 : ZMod 715827883) ^ (6 : ℕ) = 15625 := calc
    _ = (5 : ZMod 715827883) ^ (3 + 3 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 3 * (5 : ZMod 715827883) ^ 3 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h12 : (5 : ZMod 715827883) ^ (12 : ℕ) = 244140625 := calc
    _ = (5 : ZMod 715827883) ^ (6 + 6 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 6 * (5 : ZMod 715827883) ^ 6 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h6] <;> rfl
  have h24 : (5 : ZMod 715827883) ^ (24 : ℕ) = 578469567 := calc
    _ = (5 : ZMod 715827883) ^ (12 + 12 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 12 * (5 : ZMod 715827883) ^ 12 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h12] <;> rfl
  have h48 : (5 : ZMod 715827883) ^ (48 : ℕ) = 249718647 := calc
    _ = (5 : ZMod 715827883) ^ (24 + 24 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 24 * (5 : ZMod 715827883) ^ 24 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h24] <;> rfl
  have h97 : (5 : ZMod 715827883) ^ (97 : ℕ) = 407814260 := calc
    _ = (5 : ZMod 715827883) ^ (48 + 48 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 48 * (5 : ZMod 715827883) ^ 48 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h48] <;> rfl
  have h195 : (5 : ZMod 715827883) ^ (195 : ℕ) = 141366879 := calc
    _ = (5 : ZMod 715827883) ^ (97 + 97 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 97 * (5 : ZMod 715827883) ^ 97 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h97] <;> rfl
  have h390 : (5 : ZMod 715827883) ^ (390 : ℕ) = 687284776 := calc
    _ = (5 : ZMod 715827883) ^ (195 + 195 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 195 * (5 : ZMod 715827883) ^ 195 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h195] <;> rfl
  have h780 : (5 : ZMod 715827883) ^ (780 : ℕ) = 189595244 := calc
    _ = (5 : ZMod 715827883) ^ (390 + 390 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 390 * (5 : ZMod 715827883) ^ 390 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h390] <;> rfl
  have h1560 : (5 : ZMod 715827883) ^ (1560 : ℕ) = 693135579 := calc
    _ = (5 : ZMod 715827883) ^ (780 + 780 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 780 * (5 : ZMod 715827883) ^ 780 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h780] <;> rfl
  have h3120 : (5 : ZMod 715827883) ^ (3120 : ℕ) = 567429887 := calc
    _ = (5 : ZMod 715827883) ^ (1560 + 1560 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1560 * (5 : ZMod 715827883) ^ 1560 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1560] <;> rfl
  have h6241 : (5 : ZMod 715827883) ^ (6241 : ℕ) = 5013130 := calc
    _ = (5 : ZMod 715827883) ^ (3120 + 3120 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 3120 * (5 : ZMod 715827883) ^ 3120 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3120] <;> rfl
  have h12483 : (5 : ZMod 715827883) ^ (12483 : ℕ) = 219574797 := calc
    _ = (5 : ZMod 715827883) ^ (6241 + 6241 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 6241 * (5 : ZMod 715827883) ^ 6241 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h6241] <;> rfl
  have h24966 : (5 : ZMod 715827883) ^ (24966 : ℕ) = 498401679 := calc
    _ = (5 : ZMod 715827883) ^ (12483 + 12483 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 12483 * (5 : ZMod 715827883) ^ 12483 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h12483] <;> rfl
  have h49932 : (5 : ZMod 715827883) ^ (49932 : ℕ) = 324233526 := calc
    _ = (5 : ZMod 715827883) ^ (24966 + 24966 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 24966 * (5 : ZMod 715827883) ^ 24966 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h24966] <;> rfl
  have h99864 : (5 : ZMod 715827883) ^ (99864 : ℕ) = 268503160 := calc
    _ = (5 : ZMod 715827883) ^ (49932 + 49932 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 49932 * (5 : ZMod 715827883) ^ 49932 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h49932] <;> rfl
  have h199728 : (5 : ZMod 715827883) ^ (199728 : ℕ) = 255292960 := calc
    _ = (5 : ZMod 715827883) ^ (99864 + 99864 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 99864 * (5 : ZMod 715827883) ^ 99864 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h99864] <;> rfl
  have h399457 : (5 : ZMod 715827883) ^ (399457 : ℕ) = 272375147 := calc
    _ = (5 : ZMod 715827883) ^ (199728 + 199728 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 199728 * (5 : ZMod 715827883) ^ 199728 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h199728] <;> rfl
  have h798915 : (5 : ZMod 715827883) ^ (798915 : ℕ) = 68030040 := calc
    _ = (5 : ZMod 715827883) ^ (399457 + 399457 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 399457 * (5 : ZMod 715827883) ^ 399457 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h399457] <;> rfl
  have h1597830 : (5 : ZMod 715827883) ^ (1597830 : ℕ) = 664940837 := calc
    _ = (5 : ZMod 715827883) ^ (798915 + 798915 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 798915 * (5 : ZMod 715827883) ^ 798915 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h798915] <;> rfl
  have h3195660 : (5 : ZMod 715827883) ^ (3195660 : ℕ) = 547894925 := calc
    _ = (5 : ZMod 715827883) ^ (1597830 + 1597830 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1597830 * (5 : ZMod 715827883) ^ 1597830 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1597830] <;> rfl
  have h6391320 : (5 : ZMod 715827883) ^ (6391320 : ℕ) = 117799934 := calc
    _ = (5 : ZMod 715827883) ^ (3195660 + 3195660 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 3195660 * (5 : ZMod 715827883) ^ 3195660 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3195660] <;> rfl
  have h12782640 : (5 : ZMod 715827883) ^ (12782640 : ℕ) = 574759139 := calc
    _ = (5 : ZMod 715827883) ^ (6391320 + 6391320 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 6391320 * (5 : ZMod 715827883) ^ 6391320 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h6391320] <;> rfl
  have h25565281 : (5 : ZMod 715827883) ^ (25565281 : ℕ) = 30978454 := calc
    _ = (5 : ZMod 715827883) ^ (12782640 + 12782640 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 12782640 * (5 : ZMod 715827883) ^ 12782640 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h12782640] <;> rfl
  have h51130563 : (5 : ZMod 715827883) ^ (51130563 : ℕ) = 628210523 := calc
    _ = (5 : ZMod 715827883) ^ (25565281 + 25565281 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 25565281 * (5 : ZMod 715827883) ^ 25565281 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h25565281] <;> rfl
  have h102261126 : (5 : ZMod 715827883) ^ (102261126 : ℕ) = 131416656 := calc
    _ = (5 : ZMod 715827883) ^ (51130563 + 51130563 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 51130563 * (5 : ZMod 715827883) ^ 51130563 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h51130563] <;> rfl
  exact h102261126

private theorem mod_715827883_65075262 : (5 : ZMod 715827883) ^ (65075262 : ℕ) = 423957234 := by
  have h1 : (5 : ZMod 715827883) ^ (1 : ℕ) = 5 := rfl
  have h3 : (5 : ZMod 715827883) ^ (3 : ℕ) = 125 := calc
    _ = (5 : ZMod 715827883) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1 * (5 : ZMod 715827883) ^ 1 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h7 : (5 : ZMod 715827883) ^ (7 : ℕ) = 78125 := calc
    _ = (5 : ZMod 715827883) ^ (3 + 3 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 3 * (5 : ZMod 715827883) ^ 3 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h15 : (5 : ZMod 715827883) ^ (15 : ℕ) = 452807039 := calc
    _ = (5 : ZMod 715827883) ^ (7 + 7 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 7 * (5 : ZMod 715827883) ^ 7 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7] <;> rfl
  have h31 : (5 : ZMod 715827883) ^ (31 : ℕ) = 573184436 := calc
    _ = (5 : ZMod 715827883) ^ (15 + 15 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 15 * (5 : ZMod 715827883) ^ 15 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h15] <;> rfl
  have h62 : (5 : ZMod 715827883) ^ (62 : ℕ) = 232493157 := calc
    _ = (5 : ZMod 715827883) ^ (31 + 31 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 31 * (5 : ZMod 715827883) ^ 31 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h31] <;> rfl
  have h124 : (5 : ZMod 715827883) ^ (124 : ℕ) = 515880420 := calc
    _ = (5 : ZMod 715827883) ^ (62 + 62 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 62 * (5 : ZMod 715827883) ^ 62 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h62] <;> rfl
  have h248 : (5 : ZMod 715827883) ^ (248 : ℕ) = 694586369 := calc
    _ = (5 : ZMod 715827883) ^ (124 + 124 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 124 * (5 : ZMod 715827883) ^ 124 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h124] <;> rfl
  have h496 : (5 : ZMod 715827883) ^ (496 : ℕ) = 569971753 := calc
    _ = (5 : ZMod 715827883) ^ (248 + 248 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 248 * (5 : ZMod 715827883) ^ 248 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h248] <;> rfl
  have h992 : (5 : ZMod 715827883) ^ (992 : ℕ) = 396980433 := calc
    _ = (5 : ZMod 715827883) ^ (496 + 496 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 496 * (5 : ZMod 715827883) ^ 496 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h496] <;> rfl
  have h1985 : (5 : ZMod 715827883) ^ (1985 : ℕ) = 387680155 := calc
    _ = (5 : ZMod 715827883) ^ (992 + 992 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 992 * (5 : ZMod 715827883) ^ 992 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h992] <;> rfl
  have h3971 : (5 : ZMod 715827883) ^ (3971 : ℕ) = 432447992 := calc
    _ = (5 : ZMod 715827883) ^ (1985 + 1985 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1985 * (5 : ZMod 715827883) ^ 1985 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1985] <;> rfl
  have h7943 : (5 : ZMod 715827883) ^ (7943 : ℕ) = 635616520 := calc
    _ = (5 : ZMod 715827883) ^ (3971 + 3971 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 3971 * (5 : ZMod 715827883) ^ 3971 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3971] <;> rfl
  have h15887 : (5 : ZMod 715827883) ^ (15887 : ℕ) = 119634249 := calc
    _ = (5 : ZMod 715827883) ^ (7943 + 7943 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 7943 * (5 : ZMod 715827883) ^ 7943 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7943] <;> rfl
  have h31775 : (5 : ZMod 715827883) ^ (31775 : ℕ) = 370582183 := calc
    _ = (5 : ZMod 715827883) ^ (15887 + 15887 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 15887 * (5 : ZMod 715827883) ^ 15887 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h15887] <;> rfl
  have h63550 : (5 : ZMod 715827883) ^ (63550 : ℕ) = 205257991 := calc
    _ = (5 : ZMod 715827883) ^ (31775 + 31775 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 31775 * (5 : ZMod 715827883) ^ 31775 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h31775] <;> rfl
  have h127100 : (5 : ZMod 715827883) ^ (127100 : ℕ) = 393924600 := calc
    _ = (5 : ZMod 715827883) ^ (63550 + 63550 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 63550 * (5 : ZMod 715827883) ^ 63550 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h63550] <;> rfl
  have h254200 : (5 : ZMod 715827883) ^ (254200 : ℕ) = 397349464 := calc
    _ = (5 : ZMod 715827883) ^ (127100 + 127100 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 127100 * (5 : ZMod 715827883) ^ 127100 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h127100] <;> rfl
  have h508400 : (5 : ZMod 715827883) ^ (508400 : ℕ) = 199839455 := calc
    _ = (5 : ZMod 715827883) ^ (254200 + 254200 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 254200 * (5 : ZMod 715827883) ^ 254200 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h254200] <;> rfl
  have h1016800 : (5 : ZMod 715827883) ^ (1016800 : ℕ) = 678705351 := calc
    _ = (5 : ZMod 715827883) ^ (508400 + 508400 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 508400 * (5 : ZMod 715827883) ^ 508400 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h508400] <;> rfl
  have h2033601 : (5 : ZMod 715827883) ^ (2033601 : ℕ) = 169241018 := calc
    _ = (5 : ZMod 715827883) ^ (1016800 + 1016800 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1016800 * (5 : ZMod 715827883) ^ 1016800 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1016800] <;> rfl
  have h4067203 : (5 : ZMod 715827883) ^ (4067203 : ℕ) = 81501222 := calc
    _ = (5 : ZMod 715827883) ^ (2033601 + 2033601 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 2033601 * (5 : ZMod 715827883) ^ 2033601 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2033601] <;> rfl
  have h8134407 : (5 : ZMod 715827883) ^ (8134407 : ℕ) = 408924027 := calc
    _ = (5 : ZMod 715827883) ^ (4067203 + 4067203 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 4067203 * (5 : ZMod 715827883) ^ 4067203 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4067203] <;> rfl
  have h16268815 : (5 : ZMod 715827883) ^ (16268815 : ℕ) = 436305959 := calc
    _ = (5 : ZMod 715827883) ^ (8134407 + 8134407 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 8134407 * (5 : ZMod 715827883) ^ 8134407 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8134407] <;> rfl
  have h32537631 : (5 : ZMod 715827883) ^ (32537631 : ℕ) = 422799013 := calc
    _ = (5 : ZMod 715827883) ^ (16268815 + 16268815 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 16268815 * (5 : ZMod 715827883) ^ 16268815 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h16268815] <;> rfl
  have h65075262 : (5 : ZMod 715827883) ^ (65075262 : ℕ) = 423957234 := calc
    _ = (5 : ZMod 715827883) ^ (32537631 + 32537631 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 32537631 * (5 : ZMod 715827883) ^ 32537631 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h32537631] <;> rfl
  exact h65075262

private theorem mod_715827883_23091222 : (5 : ZMod 715827883) ^ (23091222 : ℕ) = 4096 := by
  have h1 : (5 : ZMod 715827883) ^ (1 : ℕ) = 5 := rfl
  have h2 : (5 : ZMod 715827883) ^ (2 : ℕ) = 25 := calc
    _ = (5 : ZMod 715827883) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1 * (5 : ZMod 715827883) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h5 : (5 : ZMod 715827883) ^ (5 : ℕ) = 3125 := calc
    _ = (5 : ZMod 715827883) ^ (2 + 2 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 2 * (5 : ZMod 715827883) ^ 2 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h11 : (5 : ZMod 715827883) ^ (11 : ℕ) = 48828125 := calc
    _ = (5 : ZMod 715827883) ^ (5 + 5 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 5 * (5 : ZMod 715827883) ^ 5 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5] <;> rfl
  have h22 : (5 : ZMod 715827883) ^ (22 : ℕ) = 51771898 := calc
    _ = (5 : ZMod 715827883) ^ (11 + 11 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 11 * (5 : ZMod 715827883) ^ 11 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h11] <;> rfl
  have h44 : (5 : ZMod 715827883) ^ (44 : ℕ) = 677286396 := calc
    _ = (5 : ZMod 715827883) ^ (22 + 22 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 22 * (5 : ZMod 715827883) ^ 22 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h22] <;> rfl
  have h88 : (5 : ZMod 715827883) ^ (88 : ℕ) = 283731017 := calc
    _ = (5 : ZMod 715827883) ^ (44 + 44 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 44 * (5 : ZMod 715827883) ^ 44 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h44] <;> rfl
  have h176 : (5 : ZMod 715827883) ^ (176 : ℕ) = 658796421 := calc
    _ = (5 : ZMod 715827883) ^ (88 + 88 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 88 * (5 : ZMod 715827883) ^ 88 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h88] <;> rfl
  have h352 : (5 : ZMod 715827883) ^ (352 : ℕ) = 333147448 := calc
    _ = (5 : ZMod 715827883) ^ (176 + 176 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 176 * (5 : ZMod 715827883) ^ 176 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h176] <;> rfl
  have h704 : (5 : ZMod 715827883) ^ (704 : ℕ) = 67029590 := calc
    _ = (5 : ZMod 715827883) ^ (352 + 352 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 352 * (5 : ZMod 715827883) ^ 352 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h352] <;> rfl
  have h1409 : (5 : ZMod 715827883) ^ (1409 : ℕ) = 362339968 := calc
    _ = (5 : ZMod 715827883) ^ (704 + 704 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 704 * (5 : ZMod 715827883) ^ 704 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h704] <;> rfl
  have h2818 : (5 : ZMod 715827883) ^ (2818 : ℕ) = 543689495 := calc
    _ = (5 : ZMod 715827883) ^ (1409 + 1409 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1409 * (5 : ZMod 715827883) ^ 1409 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1409] <;> rfl
  have h5637 : (5 : ZMod 715827883) ^ (5637 : ℕ) = 651241922 := calc
    _ = (5 : ZMod 715827883) ^ (2818 + 2818 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 2818 * (5 : ZMod 715827883) ^ 2818 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2818] <;> rfl
  have h11275 : (5 : ZMod 715827883) ^ (11275 : ℕ) = 509364094 := calc
    _ = (5 : ZMod 715827883) ^ (5637 + 5637 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 5637 * (5 : ZMod 715827883) ^ 5637 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5637] <;> rfl
  have h22550 : (5 : ZMod 715827883) ^ (22550 : ℕ) = 570312869 := calc
    _ = (5 : ZMod 715827883) ^ (11275 + 11275 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 11275 * (5 : ZMod 715827883) ^ 11275 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h11275] <;> rfl
  have h45100 : (5 : ZMod 715827883) ^ (45100 : ℕ) = 307722513 := calc
    _ = (5 : ZMod 715827883) ^ (22550 + 22550 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 22550 * (5 : ZMod 715827883) ^ 22550 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h22550] <;> rfl
  have h90200 : (5 : ZMod 715827883) ^ (90200 : ℕ) = 249096184 := calc
    _ = (5 : ZMod 715827883) ^ (45100 + 45100 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 45100 * (5 : ZMod 715827883) ^ 45100 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h45100] <;> rfl
  have h180400 : (5 : ZMod 715827883) ^ (180400 : ℕ) = 228804764 := calc
    _ = (5 : ZMod 715827883) ^ (90200 + 90200 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 90200 * (5 : ZMod 715827883) ^ 90200 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h90200] <;> rfl
  have h360800 : (5 : ZMod 715827883) ^ (360800 : ℕ) = 209112752 := calc
    _ = (5 : ZMod 715827883) ^ (180400 + 180400 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 180400 * (5 : ZMod 715827883) ^ 180400 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h180400] <;> rfl
  have h721600 : (5 : ZMod 715827883) ^ (721600 : ℕ) = 87972174 := calc
    _ = (5 : ZMod 715827883) ^ (360800 + 360800 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 360800 * (5 : ZMod 715827883) ^ 360800 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h360800] <;> rfl
  have h1443201 : (5 : ZMod 715827883) ^ (1443201 : ℕ) = 530165784 := calc
    _ = (5 : ZMod 715827883) ^ (721600 + 721600 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 721600 * (5 : ZMod 715827883) ^ 721600 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h721600] <;> rfl
  have h2886402 : (5 : ZMod 715827883) ^ (2886402 : ℕ) = 324611522 := calc
    _ = (5 : ZMod 715827883) ^ (1443201 + 1443201 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1443201 * (5 : ZMod 715827883) ^ 1443201 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1443201] <;> rfl
  have h5772805 : (5 : ZMod 715827883) ^ (5772805 : ℕ) = 958933 := calc
    _ = (5 : ZMod 715827883) ^ (2886402 + 2886402 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 2886402 * (5 : ZMod 715827883) ^ 2886402 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2886402] <;> rfl
  have h11545611 : (5 : ZMod 715827883) ^ (11545611 : ℕ) = 715827819 := calc
    _ = (5 : ZMod 715827883) ^ (5772805 + 5772805 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 5772805 * (5 : ZMod 715827883) ^ 5772805 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5772805] <;> rfl
  have h23091222 : (5 : ZMod 715827883) ^ (23091222 : ℕ) = 4096 := calc
    _ = (5 : ZMod 715827883) ^ (11545611 + 11545611 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 11545611 * (5 : ZMod 715827883) ^ 11545611 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h11545611] <;> rfl
  exact h23091222

private theorem mod_715827883_4740582 : (5 : ZMod 715827883) ^ (4740582 : ℕ) = 451339760 := by
  have h1 : (5 : ZMod 715827883) ^ (1 : ℕ) = 5 := rfl
  have h2 : (5 : ZMod 715827883) ^ (2 : ℕ) = 25 := calc
    _ = (5 : ZMod 715827883) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1 * (5 : ZMod 715827883) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h4 : (5 : ZMod 715827883) ^ (4 : ℕ) = 625 := calc
    _ = (5 : ZMod 715827883) ^ (2 + 2 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 2 * (5 : ZMod 715827883) ^ 2 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h9 : (5 : ZMod 715827883) ^ (9 : ℕ) = 1953125 := calc
    _ = (5 : ZMod 715827883) ^ (4 + 4 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 4 * (5 : ZMod 715827883) ^ 4 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4] <;> rfl
  have h18 : (5 : ZMod 715827883) ^ (18 : ℕ) = 50477118 := calc
    _ = (5 : ZMod 715827883) ^ (9 + 9 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 9 * (5 : ZMod 715827883) ^ 9 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h9] <;> rfl
  have h36 : (5 : ZMod 715827883) ^ (36 : ℕ) = 199999234 := calc
    _ = (5 : ZMod 715827883) ^ (18 + 18 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 18 * (5 : ZMod 715827883) ^ 18 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h18] <;> rfl
  have h72 : (5 : ZMod 715827883) ^ (72 : ℕ) = 297693098 := calc
    _ = (5 : ZMod 715827883) ^ (36 + 36 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 36 * (5 : ZMod 715827883) ^ 36 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h36] <;> rfl
  have h144 : (5 : ZMod 715827883) ^ (144 : ℕ) = 43461607 := calc
    _ = (5 : ZMod 715827883) ^ (72 + 72 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 72 * (5 : ZMod 715827883) ^ 72 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h72] <;> rfl
  have h289 : (5 : ZMod 715827883) ^ (289 : ℕ) = 636221609 := calc
    _ = (5 : ZMod 715827883) ^ (144 + 144 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 144 * (5 : ZMod 715827883) ^ 144 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h144] <;> rfl
  have h578 : (5 : ZMod 715827883) ^ (578 : ℕ) = 468129312 := calc
    _ = (5 : ZMod 715827883) ^ (289 + 289 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 289 * (5 : ZMod 715827883) ^ 289 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h289] <;> rfl
  have h1157 : (5 : ZMod 715827883) ^ (1157 : ℕ) = 624644273 := calc
    _ = (5 : ZMod 715827883) ^ (578 + 578 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 578 * (5 : ZMod 715827883) ^ 578 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h578] <;> rfl
  have h2314 : (5 : ZMod 715827883) ^ (2314 : ℕ) = 349921001 := calc
    _ = (5 : ZMod 715827883) ^ (1157 + 1157 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1157 * (5 : ZMod 715827883) ^ 1157 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1157] <;> rfl
  have h4629 : (5 : ZMod 715827883) ^ (4629 : ℕ) = 338662454 := calc
    _ = (5 : ZMod 715827883) ^ (2314 + 2314 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 2314 * (5 : ZMod 715827883) ^ 2314 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2314] <;> rfl
  have h9258 : (5 : ZMod 715827883) ^ (9258 : ℕ) = 63496377 := calc
    _ = (5 : ZMod 715827883) ^ (4629 + 4629 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 4629 * (5 : ZMod 715827883) ^ 4629 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4629] <;> rfl
  have h18517 : (5 : ZMod 715827883) ^ (18517 : ℕ) = 40596704 := calc
    _ = (5 : ZMod 715827883) ^ (9258 + 9258 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 9258 * (5 : ZMod 715827883) ^ 9258 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h9258] <;> rfl
  have h37035 : (5 : ZMod 715827883) ^ (37035 : ℕ) = 181421744 := calc
    _ = (5 : ZMod 715827883) ^ (18517 + 18517 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 18517 * (5 : ZMod 715827883) ^ 18517 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h18517] <;> rfl
  have h74071 : (5 : ZMod 715827883) ^ (74071 : ℕ) = 498135540 := calc
    _ = (5 : ZMod 715827883) ^ (37035 + 37035 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 37035 * (5 : ZMod 715827883) ^ 37035 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h37035] <;> rfl
  have h148143 : (5 : ZMod 715827883) ^ (148143 : ℕ) = 712173468 := calc
    _ = (5 : ZMod 715827883) ^ (74071 + 74071 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 74071 * (5 : ZMod 715827883) ^ 74071 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h74071] <;> rfl
  have h296286 : (5 : ZMod 715827883) ^ (296286 : ℕ) = 264006977 := calc
    _ = (5 : ZMod 715827883) ^ (148143 + 148143 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 148143 * (5 : ZMod 715827883) ^ 148143 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h148143] <;> rfl
  have h592572 : (5 : ZMod 715827883) ^ (592572 : ℕ) = 394166490 := calc
    _ = (5 : ZMod 715827883) ^ (296286 + 296286 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 296286 * (5 : ZMod 715827883) ^ 296286 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h296286] <;> rfl
  have h1185145 : (5 : ZMod 715827883) ^ (1185145 : ℕ) = 285422819 := calc
    _ = (5 : ZMod 715827883) ^ (592572 + 592572 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 592572 * (5 : ZMod 715827883) ^ 592572 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h592572] <;> rfl
  have h2370291 : (5 : ZMod 715827883) ^ (2370291 : ℕ) = 468501449 := calc
    _ = (5 : ZMod 715827883) ^ (1185145 + 1185145 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1185145 * (5 : ZMod 715827883) ^ 1185145 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1185145] <;> rfl
  have h4740582 : (5 : ZMod 715827883) ^ (4740582 : ℕ) = 451339760 := calc
    _ = (5 : ZMod 715827883) ^ (2370291 + 2370291 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 2370291 * (5 : ZMod 715827883) ^ 2370291 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2370291] <;> rfl
  exact h4740582

private theorem mod_715827883_2162622 : (5 : ZMod 715827883) ^ (2162622 : ℕ) = 446444286 := by
  have h1 : (5 : ZMod 715827883) ^ (1 : ℕ) = 5 := rfl
  have h2 : (5 : ZMod 715827883) ^ (2 : ℕ) = 25 := calc
    _ = (5 : ZMod 715827883) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1 * (5 : ZMod 715827883) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h4 : (5 : ZMod 715827883) ^ (4 : ℕ) = 625 := calc
    _ = (5 : ZMod 715827883) ^ (2 + 2 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 2 * (5 : ZMod 715827883) ^ 2 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h8 : (5 : ZMod 715827883) ^ (8 : ℕ) = 390625 := calc
    _ = (5 : ZMod 715827883) ^ (4 + 4 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 4 * (5 : ZMod 715827883) ^ 4 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4] <;> rfl
  have h16 : (5 : ZMod 715827883) ^ (16 : ℕ) = 116551546 := calc
    _ = (5 : ZMod 715827883) ^ (8 + 8 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 8 * (5 : ZMod 715827883) ^ 8 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8] <;> rfl
  have h32 : (5 : ZMod 715827883) ^ (32 : ℕ) = 2610648 := calc
    _ = (5 : ZMod 715827883) ^ (16 + 16 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 16 * (5 : ZMod 715827883) ^ 16 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h16] <;> rfl
  have h65 : (5 : ZMod 715827883) ^ (65 : ℕ) = 428529305 := calc
    _ = (5 : ZMod 715827883) ^ (32 + 32 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 32 * (5 : ZMod 715827883) ^ 32 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h32] <;> rfl
  have h131 : (5 : ZMod 715827883) ^ (131 : ℕ) = 616343834 := calc
    _ = (5 : ZMod 715827883) ^ (65 + 65 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 65 * (5 : ZMod 715827883) ^ 65 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h65] <;> rfl
  have h263 : (5 : ZMod 715827883) ^ (263 : ℕ) = 191058414 := calc
    _ = (5 : ZMod 715827883) ^ (131 + 131 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 131 * (5 : ZMod 715827883) ^ 131 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h131] <;> rfl
  have h527 : (5 : ZMod 715827883) ^ (527 : ℕ) = 409830039 := calc
    _ = (5 : ZMod 715827883) ^ (263 + 263 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 263 * (5 : ZMod 715827883) ^ 263 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h263] <;> rfl
  have h1055 : (5 : ZMod 715827883) ^ (1055 : ℕ) = 570996059 := calc
    _ = (5 : ZMod 715827883) ^ (527 + 527 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 527 * (5 : ZMod 715827883) ^ 527 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h527] <;> rfl
  have h2111 : (5 : ZMod 715827883) ^ (2111 : ℕ) = 138186168 := calc
    _ = (5 : ZMod 715827883) ^ (1055 + 1055 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1055 * (5 : ZMod 715827883) ^ 1055 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1055] <;> rfl
  have h4223 : (5 : ZMod 715827883) ^ (4223 : ℕ) = 36958919 := calc
    _ = (5 : ZMod 715827883) ^ (2111 + 2111 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 2111 * (5 : ZMod 715827883) ^ 2111 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2111] <;> rfl
  have h8447 : (5 : ZMod 715827883) ^ (8447 : ℕ) = 147259249 := calc
    _ = (5 : ZMod 715827883) ^ (4223 + 4223 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 4223 * (5 : ZMod 715827883) ^ 4223 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4223] <;> rfl
  have h16895 : (5 : ZMod 715827883) ^ (16895 : ℕ) = 537907080 := calc
    _ = (5 : ZMod 715827883) ^ (8447 + 8447 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 8447 * (5 : ZMod 715827883) ^ 8447 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8447] <;> rfl
  have h33790 : (5 : ZMod 715827883) ^ (33790 : ℕ) = 483391795 := calc
    _ = (5 : ZMod 715827883) ^ (16895 + 16895 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 16895 * (5 : ZMod 715827883) ^ 16895 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h16895] <;> rfl
  have h67581 : (5 : ZMod 715827883) ^ (67581 : ℕ) = 293888199 := calc
    _ = (5 : ZMod 715827883) ^ (33790 + 33790 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 33790 * (5 : ZMod 715827883) ^ 33790 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h33790] <;> rfl
  have h135163 : (5 : ZMod 715827883) ^ (135163 : ℕ) = 677256635 := calc
    _ = (5 : ZMod 715827883) ^ (67581 + 67581 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 67581 * (5 : ZMod 715827883) ^ 67581 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h67581] <;> rfl
  have h270327 : (5 : ZMod 715827883) ^ (270327 : ℕ) = 26566504 := calc
    _ = (5 : ZMod 715827883) ^ (135163 + 135163 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 135163 * (5 : ZMod 715827883) ^ 135163 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h135163] <;> rfl
  have h540655 : (5 : ZMod 715827883) ^ (540655 : ℕ) = 218017850 := calc
    _ = (5 : ZMod 715827883) ^ (270327 + 270327 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 270327 * (5 : ZMod 715827883) ^ 270327 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h270327] <;> rfl
  have h1081311 : (5 : ZMod 715827883) ^ (1081311 : ℕ) = 124671656 := calc
    _ = (5 : ZMod 715827883) ^ (540655 + 540655 + 1 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 540655 * (5 : ZMod 715827883) ^ 540655 * (5 : ZMod 715827883) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h540655] <;> rfl
  have h2162622 : (5 : ZMod 715827883) ^ (2162622 : ℕ) = 446444286 := calc
    _ = (5 : ZMod 715827883) ^ (1081311 + 1081311 : ℕ) := congrArg (fun e : ℕ => (5 : ZMod 715827883) ^ e) (by rfl)
    _ = (5 : ZMod 715827883) ^ 1081311 * (5 : ZMod 715827883) ^ 1081311 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1081311] <;> rfl
  exact h2162622

private theorem prime715827883 : Nat.Prime 715827883 := by
  apply lucas_primality 715827883 (5 : ZMod 715827883)
  · exact mod_715827883_715827882
  · intro q hprime hdvd
    change q ∣ 715827882 at hdvd
    rw [show (715827882 : ℕ) = 2 * 3 * 7 * 11 * 31 * 151 * 331 by rfl] at hdvd
    simp only [hprime.dvd_mul, Nat.prime_dvd_prime_iff_eq hprime prime2, Nat.prime_dvd_prime_iff_eq hprime prime3, Nat.prime_dvd_prime_iff_eq hprime prime7, Nat.prime_dvd_prime_iff_eq hprime prime11, Nat.prime_dvd_prime_iff_eq hprime prime31, Nat.prime_dvd_prime_iff_eq hprime prime151, Nat.prime_dvd_prime_iff_eq hprime prime331] at hdvd
    rcases hdvd with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · change (5 : ZMod 715827883) ^ (357913941 : ℕ) ≠ 1
      rw [mod_715827883_357913941]
      decide +kernel
    · change (5 : ZMod 715827883) ^ (238609294 : ℕ) ≠ 1
      rw [mod_715827883_238609294]
      decide +kernel
    · change (5 : ZMod 715827883) ^ (102261126 : ℕ) ≠ 1
      rw [mod_715827883_102261126]
      decide +kernel
    · change (5 : ZMod 715827883) ^ (65075262 : ℕ) ≠ 1
      rw [mod_715827883_65075262]
      decide +kernel
    · change (5 : ZMod 715827883) ^ (23091222 : ℕ) ≠ 1
      rw [mod_715827883_23091222]
      decide +kernel
    · change (5 : ZMod 715827883) ^ (4740582 : ℕ) ≠ 1
      rw [mod_715827883_4740582]
      decide +kernel
    · change (5 : ZMod 715827883) ^ (2162622 : ℕ) ≠ 1
      rw [mod_715827883_2162622]
      decide +kernel

private theorem wPrime31 : Nat.Prime ((2 ^ 31 + 1) / 3) := by
  change Nat.Prime 715827883
  exact prime715827883

private theorem mPrime3 : Nat.Prime (2 ^ 3 - 1) := by
  change Nat.Prime 7
  exact prime7

private theorem mPrime5 : Nat.Prime (2 ^ 5 - 1) := by
  change Nat.Prime 31
  exact prime31

private theorem prime127 : Nat.Prime 127 := by norm_num

private theorem mPrime7 : Nat.Prime (2 ^ 7 - 1) := by
  change Nat.Prime 127
  exact prime127

private theorem mPrime11 : ¬ Nat.Prime (2 ^ 11 - 1) := by
  change ¬ Nat.Prime 2047
  exact Nat.not_prime_of_dvd_of_lt (m := 23) (by norm_num) (by norm_num) (by norm_num)

private theorem prime8191 : Nat.Prime 8191 := by norm_num

private theorem mPrime13 : Nat.Prime (2 ^ 13 - 1) := by
  change Nat.Prime 8191
  exact prime8191

private theorem mod_131071_131070 : (3 : ZMod 131071) ^ (131070 : ℕ) = 1 := by
  have h1 : (3 : ZMod 131071) ^ (1 : ℕ) = 3 := rfl
  have h3 : (3 : ZMod 131071) ^ (3 : ℕ) = 27 := calc
    _ = (3 : ZMod 131071) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 1 * (3 : ZMod 131071) ^ 1 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h7 : (3 : ZMod 131071) ^ (7 : ℕ) = 2187 := calc
    _ = (3 : ZMod 131071) ^ (3 + 3 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 3 * (3 : ZMod 131071) ^ 3 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h15 : (3 : ZMod 131071) ^ (15 : ℕ) = 62168 := calc
    _ = (3 : ZMod 131071) ^ (7 + 7 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 7 * (3 : ZMod 131071) ^ 7 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7] <;> rfl
  have h31 : (3 : ZMod 131071) ^ (31 : ℕ) = 40012 := calc
    _ = (3 : ZMod 131071) ^ (15 + 15 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 15 * (3 : ZMod 131071) ^ 15 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h15] <;> rfl
  have h63 : (3 : ZMod 131071) ^ (63 : ℕ) = 45779 := calc
    _ = (3 : ZMod 131071) ^ (31 + 31 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 31 * (3 : ZMod 131071) ^ 31 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h31] <;> rfl
  have h127 : (3 : ZMod 131071) ^ (127 : ℕ) = 67866 := calc
    _ = (3 : ZMod 131071) ^ (63 + 63 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 63 * (3 : ZMod 131071) ^ 63 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h63] <;> rfl
  have h255 : (3 : ZMod 131071) ^ (255 : ℕ) = 8119 := calc
    _ = (3 : ZMod 131071) ^ (127 + 127 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 127 * (3 : ZMod 131071) ^ 127 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h127] <;> rfl
  have h511 : (3 : ZMod 131071) ^ (511 : ℕ) = 99415 := calc
    _ = (3 : ZMod 131071) ^ (255 + 255 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 255 * (3 : ZMod 131071) ^ 255 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h255] <;> rfl
  have h1023 : (3 : ZMod 131071) ^ (1023 : ℕ) = 62552 := calc
    _ = (3 : ZMod 131071) ^ (511 + 511 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 511 * (3 : ZMod 131071) ^ 511 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h511] <;> rfl
  have h2047 : (3 : ZMod 131071) ^ (2047 : ℕ) = 63636 := calc
    _ = (3 : ZMod 131071) ^ (1023 + 1023 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 1023 * (3 : ZMod 131071) ^ 1023 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1023] <;> rfl
  have h4095 : (3 : ZMod 131071) ^ (4095 : ℕ) = 43711 := calc
    _ = (3 : ZMod 131071) ^ (2047 + 2047 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 2047 * (3 : ZMod 131071) ^ 2047 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2047] <;> rfl
  have h8191 : (3 : ZMod 131071) ^ (8191 : ℕ) = 88662 := calc
    _ = (3 : ZMod 131071) ^ (4095 + 4095 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 4095 * (3 : ZMod 131071) ^ 4095 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4095] <;> rfl
  have h16383 : (3 : ZMod 131071) ^ (16383 : ℕ) = 32128 := calc
    _ = (3 : ZMod 131071) ^ (8191 + 8191 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 8191 * (3 : ZMod 131071) ^ 8191 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8191] <;> rfl
  have h32767 : (3 : ZMod 131071) ^ (32767 : ℕ) = 72777 := calc
    _ = (3 : ZMod 131071) ^ (16383 + 16383 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 16383 * (3 : ZMod 131071) ^ 16383 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h16383] <;> rfl
  have h65535 : (3 : ZMod 131071) ^ (65535 : ℕ) = 131070 := calc
    _ = (3 : ZMod 131071) ^ (32767 + 32767 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 32767 * (3 : ZMod 131071) ^ 32767 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h32767] <;> rfl
  have h131070 : (3 : ZMod 131071) ^ (131070 : ℕ) = 1 := calc
    _ = (3 : ZMod 131071) ^ (65535 + 65535 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 65535 * (3 : ZMod 131071) ^ 65535 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h65535] <;> rfl
  exact h131070

private theorem mod_131071_65535 : (3 : ZMod 131071) ^ (65535 : ℕ) = 131070 := by
  have h1 : (3 : ZMod 131071) ^ (1 : ℕ) = 3 := rfl
  have h3 : (3 : ZMod 131071) ^ (3 : ℕ) = 27 := calc
    _ = (3 : ZMod 131071) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 1 * (3 : ZMod 131071) ^ 1 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h7 : (3 : ZMod 131071) ^ (7 : ℕ) = 2187 := calc
    _ = (3 : ZMod 131071) ^ (3 + 3 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 3 * (3 : ZMod 131071) ^ 3 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h15 : (3 : ZMod 131071) ^ (15 : ℕ) = 62168 := calc
    _ = (3 : ZMod 131071) ^ (7 + 7 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 7 * (3 : ZMod 131071) ^ 7 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7] <;> rfl
  have h31 : (3 : ZMod 131071) ^ (31 : ℕ) = 40012 := calc
    _ = (3 : ZMod 131071) ^ (15 + 15 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 15 * (3 : ZMod 131071) ^ 15 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h15] <;> rfl
  have h63 : (3 : ZMod 131071) ^ (63 : ℕ) = 45779 := calc
    _ = (3 : ZMod 131071) ^ (31 + 31 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 31 * (3 : ZMod 131071) ^ 31 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h31] <;> rfl
  have h127 : (3 : ZMod 131071) ^ (127 : ℕ) = 67866 := calc
    _ = (3 : ZMod 131071) ^ (63 + 63 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 63 * (3 : ZMod 131071) ^ 63 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h63] <;> rfl
  have h255 : (3 : ZMod 131071) ^ (255 : ℕ) = 8119 := calc
    _ = (3 : ZMod 131071) ^ (127 + 127 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 127 * (3 : ZMod 131071) ^ 127 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h127] <;> rfl
  have h511 : (3 : ZMod 131071) ^ (511 : ℕ) = 99415 := calc
    _ = (3 : ZMod 131071) ^ (255 + 255 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 255 * (3 : ZMod 131071) ^ 255 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h255] <;> rfl
  have h1023 : (3 : ZMod 131071) ^ (1023 : ℕ) = 62552 := calc
    _ = (3 : ZMod 131071) ^ (511 + 511 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 511 * (3 : ZMod 131071) ^ 511 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h511] <;> rfl
  have h2047 : (3 : ZMod 131071) ^ (2047 : ℕ) = 63636 := calc
    _ = (3 : ZMod 131071) ^ (1023 + 1023 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 1023 * (3 : ZMod 131071) ^ 1023 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1023] <;> rfl
  have h4095 : (3 : ZMod 131071) ^ (4095 : ℕ) = 43711 := calc
    _ = (3 : ZMod 131071) ^ (2047 + 2047 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 2047 * (3 : ZMod 131071) ^ 2047 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2047] <;> rfl
  have h8191 : (3 : ZMod 131071) ^ (8191 : ℕ) = 88662 := calc
    _ = (3 : ZMod 131071) ^ (4095 + 4095 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 4095 * (3 : ZMod 131071) ^ 4095 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4095] <;> rfl
  have h16383 : (3 : ZMod 131071) ^ (16383 : ℕ) = 32128 := calc
    _ = (3 : ZMod 131071) ^ (8191 + 8191 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 8191 * (3 : ZMod 131071) ^ 8191 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8191] <;> rfl
  have h32767 : (3 : ZMod 131071) ^ (32767 : ℕ) = 72777 := calc
    _ = (3 : ZMod 131071) ^ (16383 + 16383 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 16383 * (3 : ZMod 131071) ^ 16383 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h16383] <;> rfl
  have h65535 : (3 : ZMod 131071) ^ (65535 : ℕ) = 131070 := calc
    _ = (3 : ZMod 131071) ^ (32767 + 32767 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 32767 * (3 : ZMod 131071) ^ 32767 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h32767] <;> rfl
  exact h65535

private theorem mod_131071_43690 : (3 : ZMod 131071) ^ (43690 : ℕ) = 109165 := by
  have h1 : (3 : ZMod 131071) ^ (1 : ℕ) = 3 := rfl
  have h2 : (3 : ZMod 131071) ^ (2 : ℕ) = 9 := calc
    _ = (3 : ZMod 131071) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 1 * (3 : ZMod 131071) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h5 : (3 : ZMod 131071) ^ (5 : ℕ) = 243 := calc
    _ = (3 : ZMod 131071) ^ (2 + 2 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 2 * (3 : ZMod 131071) ^ 2 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h10 : (3 : ZMod 131071) ^ (10 : ℕ) = 59049 := calc
    _ = (3 : ZMod 131071) ^ (5 + 5 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 5 * (3 : ZMod 131071) ^ 5 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5] <;> rfl
  have h21 : (3 : ZMod 131071) ^ (21 : ℕ) = 100977 := calc
    _ = (3 : ZMod 131071) ^ (10 + 10 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 10 * (3 : ZMod 131071) ^ 10 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10] <;> rfl
  have h42 : (3 : ZMod 131071) ^ (42 : ℕ) = 79297 := calc
    _ = (3 : ZMod 131071) ^ (21 + 21 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 21 * (3 : ZMod 131071) ^ 21 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21] <;> rfl
  have h85 : (3 : ZMod 131071) ^ (85 : ℕ) = 42165 := calc
    _ = (3 : ZMod 131071) ^ (42 + 42 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 42 * (3 : ZMod 131071) ^ 42 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h42] <;> rfl
  have h170 : (3 : ZMod 131071) ^ (170 : ℕ) = 40181 := calc
    _ = (3 : ZMod 131071) ^ (85 + 85 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 85 * (3 : ZMod 131071) ^ 85 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h85] <;> rfl
  have h341 : (3 : ZMod 131071) ^ (341 : ℕ) = 71620 := calc
    _ = (3 : ZMod 131071) ^ (170 + 170 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 170 * (3 : ZMod 131071) ^ 170 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h170] <;> rfl
  have h682 : (3 : ZMod 131071) ^ (682 : ℕ) = 91886 := calc
    _ = (3 : ZMod 131071) ^ (341 + 341 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 341 * (3 : ZMod 131071) ^ 341 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h341] <;> rfl
  have h1365 : (3 : ZMod 131071) ^ (1365 : ℕ) = 33451 := calc
    _ = (3 : ZMod 131071) ^ (682 + 682 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 682 * (3 : ZMod 131071) ^ 682 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h682] <;> rfl
  have h2730 : (3 : ZMod 131071) ^ (2730 : ℕ) = 16274 := calc
    _ = (3 : ZMod 131071) ^ (1365 + 1365 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 1365 * (3 : ZMod 131071) ^ 1365 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1365] <;> rfl
  have h5461 : (3 : ZMod 131071) ^ (5461 : ℕ) = 107897 := calc
    _ = (3 : ZMod 131071) ^ (2730 + 2730 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 2730 * (3 : ZMod 131071) ^ 2730 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2730] <;> rfl
  have h10922 : (3 : ZMod 131071) ^ (10922 : ℕ) = 36389 := calc
    _ = (3 : ZMod 131071) ^ (5461 + 5461 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 5461 * (3 : ZMod 131071) ^ 5461 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5461] <;> rfl
  have h21845 : (3 : ZMod 131071) ^ (21845 : ℕ) = 109166 := calc
    _ = (3 : ZMod 131071) ^ (10922 + 10922 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 10922 * (3 : ZMod 131071) ^ 10922 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10922] <;> rfl
  have h43690 : (3 : ZMod 131071) ^ (43690 : ℕ) = 109165 := calc
    _ = (3 : ZMod 131071) ^ (21845 + 21845 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 21845 * (3 : ZMod 131071) ^ 21845 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21845] <;> rfl
  exact h43690

private theorem mod_131071_26214 : (3 : ZMod 131071) ^ (26214 : ℕ) = 119782 := by
  have h1 : (3 : ZMod 131071) ^ (1 : ℕ) = 3 := rfl
  have h3 : (3 : ZMod 131071) ^ (3 : ℕ) = 27 := calc
    _ = (3 : ZMod 131071) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 1 * (3 : ZMod 131071) ^ 1 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h6 : (3 : ZMod 131071) ^ (6 : ℕ) = 729 := calc
    _ = (3 : ZMod 131071) ^ (3 + 3 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 3 * (3 : ZMod 131071) ^ 3 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h12 : (3 : ZMod 131071) ^ (12 : ℕ) = 7157 := calc
    _ = (3 : ZMod 131071) ^ (6 + 6 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 6 * (3 : ZMod 131071) ^ 6 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h6] <;> rfl
  have h25 : (3 : ZMod 131071) ^ (25 : ℕ) = 52735 := calc
    _ = (3 : ZMod 131071) ^ (12 + 12 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 12 * (3 : ZMod 131071) ^ 12 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h12] <;> rfl
  have h51 : (3 : ZMod 131071) ^ (51 : ℕ) = 9383 := calc
    _ = (3 : ZMod 131071) ^ (25 + 25 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 25 * (3 : ZMod 131071) ^ 25 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h25] <;> rfl
  have h102 : (3 : ZMod 131071) ^ (102 : ℕ) = 92048 := calc
    _ = (3 : ZMod 131071) ^ (51 + 51 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 51 * (3 : ZMod 131071) ^ 51 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h51] <;> rfl
  have h204 : (3 : ZMod 131071) ^ (204 : ℕ) = 11651 := calc
    _ = (3 : ZMod 131071) ^ (102 + 102 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 102 * (3 : ZMod 131071) ^ 102 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h102] <;> rfl
  have h409 : (3 : ZMod 131071) ^ (409 : ℕ) = 130877 := calc
    _ = (3 : ZMod 131071) ^ (204 + 204 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 204 * (3 : ZMod 131071) ^ 204 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h204] <;> rfl
  have h819 : (3 : ZMod 131071) ^ (819 : ℕ) = 112908 := calc
    _ = (3 : ZMod 131071) ^ (409 + 409 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 409 * (3 : ZMod 131071) ^ 409 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h409] <;> rfl
  have h1638 : (3 : ZMod 131071) ^ (1638 : ℕ) = 119933 := calc
    _ = (3 : ZMod 131071) ^ (819 + 819 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 819 * (3 : ZMod 131071) ^ 819 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h819] <;> rfl
  have h3276 : (3 : ZMod 131071) ^ (3276 : ℕ) = 61878 := calc
    _ = (3 : ZMod 131071) ^ (1638 + 1638 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 1638 * (3 : ZMod 131071) ^ 1638 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1638] <;> rfl
  have h6553 : (3 : ZMod 131071) ^ (6553 : ℕ) = 122496 := calc
    _ = (3 : ZMod 131071) ^ (3276 + 3276 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 3276 * (3 : ZMod 131071) ^ 3276 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3276] <;> rfl
  have h13107 : (3 : ZMod 131071) ^ (13107 : ℕ) = 130453 := calc
    _ = (3 : ZMod 131071) ^ (6553 + 6553 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 6553 * (3 : ZMod 131071) ^ 6553 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h6553] <;> rfl
  have h26214 : (3 : ZMod 131071) ^ (26214 : ℕ) = 119782 := calc
    _ = (3 : ZMod 131071) ^ (13107 + 13107 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 13107 * (3 : ZMod 131071) ^ 13107 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h13107] <;> rfl
  exact h26214

private theorem mod_131071_7710 : (3 : ZMod 131071) ^ (7710 : ℕ) = 32768 := by
  have h1 : (3 : ZMod 131071) ^ (1 : ℕ) = 3 := rfl
  have h3 : (3 : ZMod 131071) ^ (3 : ℕ) = 27 := calc
    _ = (3 : ZMod 131071) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 1 * (3 : ZMod 131071) ^ 1 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h7 : (3 : ZMod 131071) ^ (7 : ℕ) = 2187 := calc
    _ = (3 : ZMod 131071) ^ (3 + 3 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 3 * (3 : ZMod 131071) ^ 3 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h15 : (3 : ZMod 131071) ^ (15 : ℕ) = 62168 := calc
    _ = (3 : ZMod 131071) ^ (7 + 7 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 7 * (3 : ZMod 131071) ^ 7 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7] <;> rfl
  have h30 : (3 : ZMod 131071) ^ (30 : ℕ) = 100718 := calc
    _ = (3 : ZMod 131071) ^ (15 + 15 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 15 * (3 : ZMod 131071) ^ 15 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h15] <;> rfl
  have h60 : (3 : ZMod 131071) ^ (60 : ℕ) = 6550 := calc
    _ = (3 : ZMod 131071) ^ (30 + 30 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 30 * (3 : ZMod 131071) ^ 30 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h30] <;> rfl
  have h120 : (3 : ZMod 131071) ^ (120 : ℕ) = 42283 := calc
    _ = (3 : ZMod 131071) ^ (60 + 60 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 60 * (3 : ZMod 131071) ^ 60 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h60] <;> rfl
  have h240 : (3 : ZMod 131071) ^ (240 : ℕ) = 43649 := calc
    _ = (3 : ZMod 131071) ^ (120 + 120 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 120 * (3 : ZMod 131071) ^ 120 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h120] <;> rfl
  have h481 : (3 : ZMod 131071) ^ (481 : ℕ) = 92506 := calc
    _ = (3 : ZMod 131071) ^ (240 + 240 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 240 * (3 : ZMod 131071) ^ 240 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h240] <;> rfl
  have h963 : (3 : ZMod 131071) ^ (963 : ℕ) = 120835 := calc
    _ = (3 : ZMod 131071) ^ (481 + 481 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 481 * (3 : ZMod 131071) ^ 481 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h481] <;> rfl
  have h1927 : (3 : ZMod 131071) ^ (1927 : ℕ) = 18830 := calc
    _ = (3 : ZMod 131071) ^ (963 + 963 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 963 * (3 : ZMod 131071) ^ 963 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h963] <;> rfl
  have h3855 : (3 : ZMod 131071) ^ (3855 : ℕ) = 65535 := calc
    _ = (3 : ZMod 131071) ^ (1927 + 1927 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 1927 * (3 : ZMod 131071) ^ 1927 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1927] <;> rfl
  have h7710 : (3 : ZMod 131071) ^ (7710 : ℕ) = 32768 := calc
    _ = (3 : ZMod 131071) ^ (3855 + 3855 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 3855 * (3 : ZMod 131071) ^ 3855 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3855] <;> rfl
  exact h7710

private theorem mod_131071_510 : (3 : ZMod 131071) ^ (510 : ℕ) = 120519 := by
  have h1 : (3 : ZMod 131071) ^ (1 : ℕ) = 3 := rfl
  have h3 : (3 : ZMod 131071) ^ (3 : ℕ) = 27 := calc
    _ = (3 : ZMod 131071) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 1 * (3 : ZMod 131071) ^ 1 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h7 : (3 : ZMod 131071) ^ (7 : ℕ) = 2187 := calc
    _ = (3 : ZMod 131071) ^ (3 + 3 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 3 * (3 : ZMod 131071) ^ 3 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h15 : (3 : ZMod 131071) ^ (15 : ℕ) = 62168 := calc
    _ = (3 : ZMod 131071) ^ (7 + 7 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 7 * (3 : ZMod 131071) ^ 7 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7] <;> rfl
  have h31 : (3 : ZMod 131071) ^ (31 : ℕ) = 40012 := calc
    _ = (3 : ZMod 131071) ^ (15 + 15 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 15 * (3 : ZMod 131071) ^ 15 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h15] <;> rfl
  have h63 : (3 : ZMod 131071) ^ (63 : ℕ) = 45779 := calc
    _ = (3 : ZMod 131071) ^ (31 + 31 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 31 * (3 : ZMod 131071) ^ 31 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h31] <;> rfl
  have h127 : (3 : ZMod 131071) ^ (127 : ℕ) = 67866 := calc
    _ = (3 : ZMod 131071) ^ (63 + 63 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 63 * (3 : ZMod 131071) ^ 63 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h63] <;> rfl
  have h255 : (3 : ZMod 131071) ^ (255 : ℕ) = 8119 := calc
    _ = (3 : ZMod 131071) ^ (127 + 127 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 127 * (3 : ZMod 131071) ^ 127 * (3 : ZMod 131071) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h127] <;> rfl
  have h510 : (3 : ZMod 131071) ^ (510 : ℕ) = 120519 := calc
    _ = (3 : ZMod 131071) ^ (255 + 255 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 131071) ^ e) (by rfl)
    _ = (3 : ZMod 131071) ^ 255 * (3 : ZMod 131071) ^ 255 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h255] <;> rfl
  exact h510

private theorem prime131071 : Nat.Prime 131071 := by
  apply lucas_primality 131071 (3 : ZMod 131071)
  · exact mod_131071_131070
  · intro q hprime hdvd
    change q ∣ 131070 at hdvd
    rw [show (131070 : ℕ) = 2 * 3 * 5 * 17 * 257 by rfl] at hdvd
    simp only [hprime.dvd_mul, Nat.prime_dvd_prime_iff_eq hprime prime2, Nat.prime_dvd_prime_iff_eq hprime prime3, Nat.prime_dvd_prime_iff_eq hprime prime5, Nat.prime_dvd_prime_iff_eq hprime prime17, Nat.prime_dvd_prime_iff_eq hprime prime257] at hdvd
    rcases hdvd with ((((rfl | rfl) | rfl) | rfl) | rfl)
    · change (3 : ZMod 131071) ^ (65535 : ℕ) ≠ 1
      rw [mod_131071_65535]
      decide +kernel
    · change (3 : ZMod 131071) ^ (43690 : ℕ) ≠ 1
      rw [mod_131071_43690]
      decide +kernel
    · change (3 : ZMod 131071) ^ (26214 : ℕ) ≠ 1
      rw [mod_131071_26214]
      decide +kernel
    · change (3 : ZMod 131071) ^ (7710 : ℕ) ≠ 1
      rw [mod_131071_7710]
      decide +kernel
    · change (3 : ZMod 131071) ^ (510 : ℕ) ≠ 1
      rw [mod_131071_510]
      decide +kernel

private theorem mPrime17 : Nat.Prime (2 ^ 17 - 1) := by
  change Nat.Prime 131071
  exact prime131071

private theorem mod_524287_524286 : (3 : ZMod 524287) ^ (524286 : ℕ) = 1 := by
  have h1 : (3 : ZMod 524287) ^ (1 : ℕ) = 3 := rfl
  have h3 : (3 : ZMod 524287) ^ (3 : ℕ) = 27 := calc
    _ = (3 : ZMod 524287) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 1 * (3 : ZMod 524287) ^ 1 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h7 : (3 : ZMod 524287) ^ (7 : ℕ) = 2187 := calc
    _ = (3 : ZMod 524287) ^ (3 + 3 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 3 * (3 : ZMod 524287) ^ 3 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h15 : (3 : ZMod 524287) ^ (15 : ℕ) = 193158 := calc
    _ = (3 : ZMod 524287) ^ (7 + 7 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 7 * (3 : ZMod 524287) ^ 7 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7] <;> rfl
  have h31 : (3 : ZMod 524287) ^ (31 : ℕ) = 7262 := calc
    _ = (3 : ZMod 524287) ^ (15 + 15 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 15 * (3 : ZMod 524287) ^ 15 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h15] <;> rfl
  have h63 : (3 : ZMod 524287) ^ (63 : ℕ) = 399545 := calc
    _ = (3 : ZMod 524287) ^ (31 + 31 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 31 * (3 : ZMod 524287) ^ 31 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h31] <;> rfl
  have h127 : (3 : ZMod 524287) ^ (127 : ℕ) = 233786 := calc
    _ = (3 : ZMod 524287) ^ (63 + 63 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 63 * (3 : ZMod 524287) ^ 63 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h63] <;> rfl
  have h255 : (3 : ZMod 524287) ^ (255 : ℕ) = 67860 := calc
    _ = (3 : ZMod 524287) ^ (127 + 127 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 127 * (3 : ZMod 524287) ^ 127 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h127] <;> rfl
  have h511 : (3 : ZMod 524287) ^ (511 : ℕ) = 500637 := calc
    _ = (3 : ZMod 524287) ^ (255 + 255 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 255 * (3 : ZMod 524287) ^ 255 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h255] <;> rfl
  have h1023 : (3 : ZMod 524287) ^ (1023 : ℕ) = 249100 := calc
    _ = (3 : ZMod 524287) ^ (511 + 511 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 511 * (3 : ZMod 524287) ^ 511 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h511] <;> rfl
  have h2047 : (3 : ZMod 524287) ^ (2047 : ℕ) = 136354 := calc
    _ = (3 : ZMod 524287) ^ (1023 + 1023 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 1023 * (3 : ZMod 524287) ^ 1023 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1023] <;> rfl
  have h4095 : (3 : ZMod 524287) ^ (4095 : ℕ) = 443166 := calc
    _ = (3 : ZMod 524287) ^ (2047 + 2047 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 2047 * (3 : ZMod 524287) ^ 2047 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2047] <;> rfl
  have h8191 : (3 : ZMod 524287) ^ (8191 : ℕ) = 347225 := calc
    _ = (3 : ZMod 524287) ^ (4095 + 4095 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 4095 * (3 : ZMod 524287) ^ 4095 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4095] <;> rfl
  have h16383 : (3 : ZMod 524287) ^ (16383 : ℕ) = 486315 := calc
    _ = (3 : ZMod 524287) ^ (8191 + 8191 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 8191 * (3 : ZMod 524287) ^ 8191 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8191] <;> rfl
  have h32767 : (3 : ZMod 524287) ^ (32767 : ℕ) = 250602 := calc
    _ = (3 : ZMod 524287) ^ (16383 + 16383 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 16383 * (3 : ZMod 524287) ^ 16383 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h16383] <;> rfl
  have h65535 : (3 : ZMod 524287) ^ (65535 : ℕ) = 505188 := calc
    _ = (3 : ZMod 524287) ^ (32767 + 32767 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 32767 * (3 : ZMod 524287) ^ 32767 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h32767] <;> rfl
  have h131071 : (3 : ZMod 524287) ^ (131071 : ℕ) = 128434 := calc
    _ = (3 : ZMod 524287) ^ (65535 + 65535 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 65535 * (3 : ZMod 524287) ^ 65535 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h65535] <;> rfl
  have h262143 : (3 : ZMod 524287) ^ (262143 : ℕ) = 524286 := calc
    _ = (3 : ZMod 524287) ^ (131071 + 131071 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 131071 * (3 : ZMod 524287) ^ 131071 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h131071] <;> rfl
  have h524286 : (3 : ZMod 524287) ^ (524286 : ℕ) = 1 := calc
    _ = (3 : ZMod 524287) ^ (262143 + 262143 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 262143 * (3 : ZMod 524287) ^ 262143 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h262143] <;> rfl
  exact h524286

private theorem mod_524287_262143 : (3 : ZMod 524287) ^ (262143 : ℕ) = 524286 := by
  have h1 : (3 : ZMod 524287) ^ (1 : ℕ) = 3 := rfl
  have h3 : (3 : ZMod 524287) ^ (3 : ℕ) = 27 := calc
    _ = (3 : ZMod 524287) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 1 * (3 : ZMod 524287) ^ 1 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h7 : (3 : ZMod 524287) ^ (7 : ℕ) = 2187 := calc
    _ = (3 : ZMod 524287) ^ (3 + 3 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 3 * (3 : ZMod 524287) ^ 3 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h15 : (3 : ZMod 524287) ^ (15 : ℕ) = 193158 := calc
    _ = (3 : ZMod 524287) ^ (7 + 7 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 7 * (3 : ZMod 524287) ^ 7 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7] <;> rfl
  have h31 : (3 : ZMod 524287) ^ (31 : ℕ) = 7262 := calc
    _ = (3 : ZMod 524287) ^ (15 + 15 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 15 * (3 : ZMod 524287) ^ 15 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h15] <;> rfl
  have h63 : (3 : ZMod 524287) ^ (63 : ℕ) = 399545 := calc
    _ = (3 : ZMod 524287) ^ (31 + 31 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 31 * (3 : ZMod 524287) ^ 31 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h31] <;> rfl
  have h127 : (3 : ZMod 524287) ^ (127 : ℕ) = 233786 := calc
    _ = (3 : ZMod 524287) ^ (63 + 63 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 63 * (3 : ZMod 524287) ^ 63 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h63] <;> rfl
  have h255 : (3 : ZMod 524287) ^ (255 : ℕ) = 67860 := calc
    _ = (3 : ZMod 524287) ^ (127 + 127 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 127 * (3 : ZMod 524287) ^ 127 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h127] <;> rfl
  have h511 : (3 : ZMod 524287) ^ (511 : ℕ) = 500637 := calc
    _ = (3 : ZMod 524287) ^ (255 + 255 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 255 * (3 : ZMod 524287) ^ 255 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h255] <;> rfl
  have h1023 : (3 : ZMod 524287) ^ (1023 : ℕ) = 249100 := calc
    _ = (3 : ZMod 524287) ^ (511 + 511 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 511 * (3 : ZMod 524287) ^ 511 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h511] <;> rfl
  have h2047 : (3 : ZMod 524287) ^ (2047 : ℕ) = 136354 := calc
    _ = (3 : ZMod 524287) ^ (1023 + 1023 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 1023 * (3 : ZMod 524287) ^ 1023 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1023] <;> rfl
  have h4095 : (3 : ZMod 524287) ^ (4095 : ℕ) = 443166 := calc
    _ = (3 : ZMod 524287) ^ (2047 + 2047 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 2047 * (3 : ZMod 524287) ^ 2047 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2047] <;> rfl
  have h8191 : (3 : ZMod 524287) ^ (8191 : ℕ) = 347225 := calc
    _ = (3 : ZMod 524287) ^ (4095 + 4095 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 4095 * (3 : ZMod 524287) ^ 4095 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4095] <;> rfl
  have h16383 : (3 : ZMod 524287) ^ (16383 : ℕ) = 486315 := calc
    _ = (3 : ZMod 524287) ^ (8191 + 8191 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 8191 * (3 : ZMod 524287) ^ 8191 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8191] <;> rfl
  have h32767 : (3 : ZMod 524287) ^ (32767 : ℕ) = 250602 := calc
    _ = (3 : ZMod 524287) ^ (16383 + 16383 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 16383 * (3 : ZMod 524287) ^ 16383 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h16383] <;> rfl
  have h65535 : (3 : ZMod 524287) ^ (65535 : ℕ) = 505188 := calc
    _ = (3 : ZMod 524287) ^ (32767 + 32767 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 32767 * (3 : ZMod 524287) ^ 32767 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h32767] <;> rfl
  have h131071 : (3 : ZMod 524287) ^ (131071 : ℕ) = 128434 := calc
    _ = (3 : ZMod 524287) ^ (65535 + 65535 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 65535 * (3 : ZMod 524287) ^ 65535 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h65535] <;> rfl
  have h262143 : (3 : ZMod 524287) ^ (262143 : ℕ) = 524286 := calc
    _ = (3 : ZMod 524287) ^ (131071 + 131071 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 131071 * (3 : ZMod 524287) ^ 131071 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h131071] <;> rfl
  exact h262143

private theorem mod_524287_174762 : (3 : ZMod 524287) ^ (174762 : ℕ) = 69492 := by
  have h1 : (3 : ZMod 524287) ^ (1 : ℕ) = 3 := rfl
  have h2 : (3 : ZMod 524287) ^ (2 : ℕ) = 9 := calc
    _ = (3 : ZMod 524287) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 1 * (3 : ZMod 524287) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h5 : (3 : ZMod 524287) ^ (5 : ℕ) = 243 := calc
    _ = (3 : ZMod 524287) ^ (2 + 2 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 2 * (3 : ZMod 524287) ^ 2 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h10 : (3 : ZMod 524287) ^ (10 : ℕ) = 59049 := calc
    _ = (3 : ZMod 524287) ^ (5 + 5 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 5 * (3 : ZMod 524287) ^ 5 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5] <;> rfl
  have h21 : (3 : ZMod 524287) ^ (21 : ℕ) = 303266 := calc
    _ = (3 : ZMod 524287) ^ (10 + 10 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 10 * (3 : ZMod 524287) ^ 10 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10] <;> rfl
  have h42 : (3 : ZMod 524287) ^ (42 : ℕ) = 365503 := calc
    _ = (3 : ZMod 524287) ^ (21 + 21 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 21 * (3 : ZMod 524287) ^ 21 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21] <;> rfl
  have h85 : (3 : ZMod 524287) ^ (85 : ℕ) = 287626 := calc
    _ = (3 : ZMod 524287) ^ (42 + 42 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 42 * (3 : ZMod 524287) ^ 42 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h42] <;> rfl
  have h170 : (3 : ZMod 524287) ^ (170 : ℕ) = 421572 := calc
    _ = (3 : ZMod 524287) ^ (85 + 85 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 85 * (3 : ZMod 524287) ^ 85 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h85] <;> rfl
  have h341 : (3 : ZMod 524287) ^ (341 : ℕ) = 431772 := calc
    _ = (3 : ZMod 524287) ^ (170 + 170 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 170 * (3 : ZMod 524287) ^ 170 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h170] <;> rfl
  have h682 : (3 : ZMod 524287) ^ (682 : ℕ) = 39950 := calc
    _ = (3 : ZMod 524287) ^ (341 + 341 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 341 * (3 : ZMod 524287) ^ 341 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h341] <;> rfl
  have h1365 : (3 : ZMod 524287) ^ (1365 : ℕ) = 218616 := calc
    _ = (3 : ZMod 524287) ^ (682 + 682 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 682 * (3 : ZMod 524287) ^ 682 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h682] <;> rfl
  have h2730 : (3 : ZMod 524287) ^ (2730 : ℕ) = 1110 := calc
    _ = (3 : ZMod 524287) ^ (1365 + 1365 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 1365 * (3 : ZMod 524287) ^ 1365 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1365] <;> rfl
  have h5461 : (3 : ZMod 524287) ^ (5461 : ℕ) = 26291 := calc
    _ = (3 : ZMod 524287) ^ (2730 + 2730 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 2730 * (3 : ZMod 524287) ^ 2730 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2730] <;> rfl
  have h10922 : (3 : ZMod 524287) ^ (10922 : ℕ) = 206415 := calc
    _ = (3 : ZMod 524287) ^ (5461 + 5461 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 5461 * (3 : ZMod 524287) ^ 5461 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5461] <;> rfl
  have h21845 : (3 : ZMod 524287) ^ (21845 : ℕ) = 286075 := calc
    _ = (3 : ZMod 524287) ^ (10922 + 10922 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 10922 * (3 : ZMod 524287) ^ 10922 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10922] <;> rfl
  have h43690 : (3 : ZMod 524287) ^ (43690 : ℕ) = 326360 := calc
    _ = (3 : ZMod 524287) ^ (21845 + 21845 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 21845 * (3 : ZMod 524287) ^ 21845 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21845] <;> rfl
  have h87381 : (3 : ZMod 524287) ^ (87381 : ℕ) = 69493 := calc
    _ = (3 : ZMod 524287) ^ (43690 + 43690 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 43690 * (3 : ZMod 524287) ^ 43690 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h43690] <;> rfl
  have h174762 : (3 : ZMod 524287) ^ (174762 : ℕ) = 69492 := calc
    _ = (3 : ZMod 524287) ^ (87381 + 87381 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 87381 * (3 : ZMod 524287) ^ 87381 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h87381] <;> rfl
  exact h174762

private theorem mod_524287_74898 : (3 : ZMod 524287) ^ (74898 : ℕ) = 255704 := by
  have h1 : (3 : ZMod 524287) ^ (1 : ℕ) = 3 := rfl
  have h2 : (3 : ZMod 524287) ^ (2 : ℕ) = 9 := calc
    _ = (3 : ZMod 524287) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 1 * (3 : ZMod 524287) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h4 : (3 : ZMod 524287) ^ (4 : ℕ) = 81 := calc
    _ = (3 : ZMod 524287) ^ (2 + 2 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 2 * (3 : ZMod 524287) ^ 2 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h9 : (3 : ZMod 524287) ^ (9 : ℕ) = 19683 := calc
    _ = (3 : ZMod 524287) ^ (4 + 4 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 4 * (3 : ZMod 524287) ^ 4 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4] <;> rfl
  have h18 : (3 : ZMod 524287) ^ (18 : ℕ) = 496683 := calc
    _ = (3 : ZMod 524287) ^ (9 + 9 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 9 * (3 : ZMod 524287) ^ 9 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h9] <;> rfl
  have h36 : (3 : ZMod 524287) ^ (36 : ℕ) = 191805 := calc
    _ = (3 : ZMod 524287) ^ (18 + 18 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 18 * (3 : ZMod 524287) ^ 18 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h18] <;> rfl
  have h73 : (3 : ZMod 524287) ^ (73 : ℕ) = 341992 := calc
    _ = (3 : ZMod 524287) ^ (36 + 36 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 36 * (3 : ZMod 524287) ^ 36 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h36] <;> rfl
  have h146 : (3 : ZMod 524287) ^ (146 : ℕ) = 59817 := calc
    _ = (3 : ZMod 524287) ^ (73 + 73 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 73 * (3 : ZMod 524287) ^ 73 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h73] <;> rfl
  have h292 : (3 : ZMod 524287) ^ (292 : ℕ) = 339001 := calc
    _ = (3 : ZMod 524287) ^ (146 + 146 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 146 * (3 : ZMod 524287) ^ 146 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h146] <;> rfl
  have h585 : (3 : ZMod 524287) ^ (585 : ℕ) = 194247 := calc
    _ = (3 : ZMod 524287) ^ (292 + 292 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 292 * (3 : ZMod 524287) ^ 292 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h292] <;> rfl
  have h1170 : (3 : ZMod 524287) ^ (1170 : ℕ) = 10193 := calc
    _ = (3 : ZMod 524287) ^ (585 + 585 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 585 * (3 : ZMod 524287) ^ 585 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h585] <;> rfl
  have h2340 : (3 : ZMod 524287) ^ (2340 : ℕ) = 88423 := calc
    _ = (3 : ZMod 524287) ^ (1170 + 1170 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 1170 * (3 : ZMod 524287) ^ 1170 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1170] <;> rfl
  have h4681 : (3 : ZMod 524287) ^ (4681 : ℕ) = 328981 := calc
    _ = (3 : ZMod 524287) ^ (2340 + 2340 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 2340 * (3 : ZMod 524287) ^ 2340 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2340] <;> rfl
  have h9362 : (3 : ZMod 524287) ^ (9362 : ℕ) = 457238 := calc
    _ = (3 : ZMod 524287) ^ (4681 + 4681 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 4681 * (3 : ZMod 524287) ^ 4681 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4681] <;> rfl
  have h18724 : (3 : ZMod 524287) ^ (18724 : ℕ) = 331663 := calc
    _ = (3 : ZMod 524287) ^ (9362 + 9362 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 9362 * (3 : ZMod 524287) ^ 9362 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h9362] <;> rfl
  have h37449 : (3 : ZMod 524287) ^ (37449 : ℕ) = 118871 := calc
    _ = (3 : ZMod 524287) ^ (18724 + 18724 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 18724 * (3 : ZMod 524287) ^ 18724 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h18724] <;> rfl
  have h74898 : (3 : ZMod 524287) ^ (74898 : ℕ) = 255704 := calc
    _ = (3 : ZMod 524287) ^ (37449 + 37449 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 37449 * (3 : ZMod 524287) ^ 37449 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h37449] <;> rfl
  exact h74898

private theorem mod_524287_27594 : (3 : ZMod 524287) ^ (27594 : ℕ) = 256 := by
  have h1 : (3 : ZMod 524287) ^ (1 : ℕ) = 3 := rfl
  have h3 : (3 : ZMod 524287) ^ (3 : ℕ) = 27 := calc
    _ = (3 : ZMod 524287) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 1 * (3 : ZMod 524287) ^ 1 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h6 : (3 : ZMod 524287) ^ (6 : ℕ) = 729 := calc
    _ = (3 : ZMod 524287) ^ (3 + 3 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 3 * (3 : ZMod 524287) ^ 3 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h13 : (3 : ZMod 524287) ^ (13 : ℕ) = 21462 := calc
    _ = (3 : ZMod 524287) ^ (6 + 6 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 6 * (3 : ZMod 524287) ^ 6 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h6] <;> rfl
  have h26 : (3 : ZMod 524287) ^ (26 : ℕ) = 293458 := calc
    _ = (3 : ZMod 524287) ^ (13 + 13 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 13 * (3 : ZMod 524287) ^ 13 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h13] <;> rfl
  have h53 : (3 : ZMod 524287) ^ (53 : ℕ) = 412589 := calc
    _ = (3 : ZMod 524287) ^ (26 + 26 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 26 * (3 : ZMod 524287) ^ 26 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h26] <;> rfl
  have h107 : (3 : ZMod 524287) ^ (107 : ℕ) = 480682 := calc
    _ = (3 : ZMod 524287) ^ (53 + 53 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 53 * (3 : ZMod 524287) ^ 53 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h53] <;> rfl
  have h215 : (3 : ZMod 524287) ^ (215 : ℕ) = 469802 := calc
    _ = (3 : ZMod 524287) ^ (107 + 107 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 107 * (3 : ZMod 524287) ^ 107 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h107] <;> rfl
  have h431 : (3 : ZMod 524287) ^ (431 : ℕ) = 306693 := calc
    _ = (3 : ZMod 524287) ^ (215 + 215 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 215 * (3 : ZMod 524287) ^ 215 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h215] <;> rfl
  have h862 : (3 : ZMod 524287) ^ (862 : ℕ) = 362727 := calc
    _ = (3 : ZMod 524287) ^ (431 + 431 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 431 * (3 : ZMod 524287) ^ 431 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h431] <;> rfl
  have h1724 : (3 : ZMod 524287) ^ (1724 : ℕ) = 5305 := calc
    _ = (3 : ZMod 524287) ^ (862 + 862 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 862 * (3 : ZMod 524287) ^ 862 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h862] <;> rfl
  have h3449 : (3 : ZMod 524287) ^ (3449 : ℕ) = 18868 := calc
    _ = (3 : ZMod 524287) ^ (1724 + 1724 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 1724 * (3 : ZMod 524287) ^ 1724 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1724] <;> rfl
  have h6898 : (3 : ZMod 524287) ^ (6898 : ℕ) = 10551 := calc
    _ = (3 : ZMod 524287) ^ (3449 + 3449 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 3449 * (3 : ZMod 524287) ^ 3449 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3449] <;> rfl
  have h13797 : (3 : ZMod 524287) ^ (13797 : ℕ) = 524271 := calc
    _ = (3 : ZMod 524287) ^ (6898 + 6898 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 6898 * (3 : ZMod 524287) ^ 6898 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h6898] <;> rfl
  have h27594 : (3 : ZMod 524287) ^ (27594 : ℕ) = 256 := calc
    _ = (3 : ZMod 524287) ^ (13797 + 13797 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 13797 * (3 : ZMod 524287) ^ 13797 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h13797] <;> rfl
  exact h27594

private theorem mod_524287_7182 : (3 : ZMod 524287) ^ (7182 : ℕ) = 117005 := by
  have h1 : (3 : ZMod 524287) ^ (1 : ℕ) = 3 := rfl
  have h3 : (3 : ZMod 524287) ^ (3 : ℕ) = 27 := calc
    _ = (3 : ZMod 524287) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 1 * (3 : ZMod 524287) ^ 1 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h7 : (3 : ZMod 524287) ^ (7 : ℕ) = 2187 := calc
    _ = (3 : ZMod 524287) ^ (3 + 3 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 3 * (3 : ZMod 524287) ^ 3 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h14 : (3 : ZMod 524287) ^ (14 : ℕ) = 64386 := calc
    _ = (3 : ZMod 524287) ^ (7 + 7 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 7 * (3 : ZMod 524287) ^ 7 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7] <;> rfl
  have h28 : (3 : ZMod 524287) ^ (28 : ℕ) = 19687 := calc
    _ = (3 : ZMod 524287) ^ (14 + 14 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 14 * (3 : ZMod 524287) ^ 14 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h14] <;> rfl
  have h56 : (3 : ZMod 524287) ^ (56 : ℕ) = 129876 := calc
    _ = (3 : ZMod 524287) ^ (28 + 28 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 28 * (3 : ZMod 524287) ^ 28 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h28] <;> rfl
  have h112 : (3 : ZMod 524287) ^ (112 : ℕ) = 414012 := calc
    _ = (3 : ZMod 524287) ^ (56 + 56 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 56 * (3 : ZMod 524287) ^ 56 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h56] <;> rfl
  have h224 : (3 : ZMod 524287) ^ (224 : ℕ) = 262947 := calc
    _ = (3 : ZMod 524287) ^ (112 + 112 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 112 * (3 : ZMod 524287) ^ 112 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h112] <;> rfl
  have h448 : (3 : ZMod 524287) ^ (448 : ℕ) = 252397 := calc
    _ = (3 : ZMod 524287) ^ (224 + 224 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 224 * (3 : ZMod 524287) ^ 224 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h224] <;> rfl
  have h897 : (3 : ZMod 524287) ^ (897 : ℕ) = 163874 := calc
    _ = (3 : ZMod 524287) ^ (448 + 448 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 448 * (3 : ZMod 524287) ^ 448 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h448] <;> rfl
  have h1795 : (3 : ZMod 524287) ^ (1795 : ℕ) = 26060 := calc
    _ = (3 : ZMod 524287) ^ (897 + 897 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 897 * (3 : ZMod 524287) ^ 897 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h897] <;> rfl
  have h3591 : (3 : ZMod 524287) ^ (3591 : ℕ) = 515805 := calc
    _ = (3 : ZMod 524287) ^ (1795 + 1795 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 1795 * (3 : ZMod 524287) ^ 1795 * (3 : ZMod 524287) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1795] <;> rfl
  have h7182 : (3 : ZMod 524287) ^ (7182 : ℕ) = 117005 := calc
    _ = (3 : ZMod 524287) ^ (3591 + 3591 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 524287) ^ e) (by rfl)
    _ = (3 : ZMod 524287) ^ 3591 * (3 : ZMod 524287) ^ 3591 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3591] <;> rfl
  exact h7182

private theorem prime524287 : Nat.Prime 524287 := by
  apply lucas_primality 524287 (3 : ZMod 524287)
  · exact mod_524287_524286
  · intro q hprime hdvd
    change q ∣ 524286 at hdvd
    rw [show (524286 : ℕ) = 2 * 3 * 3 * 3 * 7 * 19 * 73 by rfl] at hdvd
    simp only [hprime.dvd_mul, Nat.prime_dvd_prime_iff_eq hprime prime2, Nat.prime_dvd_prime_iff_eq hprime prime3, Nat.prime_dvd_prime_iff_eq hprime prime7, Nat.prime_dvd_prime_iff_eq hprime prime19, Nat.prime_dvd_prime_iff_eq hprime prime73] at hdvd
    rcases hdvd with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · change (3 : ZMod 524287) ^ (262143 : ℕ) ≠ 1
      rw [mod_524287_262143]
      decide +kernel
    · change (3 : ZMod 524287) ^ (174762 : ℕ) ≠ 1
      rw [mod_524287_174762]
      decide +kernel
    · change (3 : ZMod 524287) ^ (174762 : ℕ) ≠ 1
      rw [mod_524287_174762]
      decide +kernel
    · change (3 : ZMod 524287) ^ (174762 : ℕ) ≠ 1
      rw [mod_524287_174762]
      decide +kernel
    · change (3 : ZMod 524287) ^ (74898 : ℕ) ≠ 1
      rw [mod_524287_74898]
      decide +kernel
    · change (3 : ZMod 524287) ^ (27594 : ℕ) ≠ 1
      rw [mod_524287_27594]
      decide +kernel
    · change (3 : ZMod 524287) ^ (7182 : ℕ) ≠ 1
      rw [mod_524287_7182]
      decide +kernel

private theorem mPrime19 : Nat.Prime (2 ^ 19 - 1) := by
  change Nat.Prime 524287
  exact prime524287

private theorem mPrime23 : ¬ Nat.Prime (2 ^ 23 - 1) := by
  change ¬ Nat.Prime 8388607
  exact Nat.not_prime_of_dvd_of_lt (m := 47) (by norm_num) (by norm_num) (by norm_num)

private theorem mPrime29 : ¬ Nat.Prime (2 ^ 29 - 1) := by
  change ¬ Nat.Prime 536870911
  exact Nat.not_prime_of_dvd_of_lt (m := 233) (by norm_num) (by norm_num) (by norm_num)

private theorem mod_2147483647_2147483646 : (7 : ZMod 2147483647) ^ (2147483646 : ℕ) = 1 := by
  have h1 : (7 : ZMod 2147483647) ^ (1 : ℕ) = 7 := rfl
  have h3 : (7 : ZMod 2147483647) ^ (3 : ℕ) = 343 := calc
    _ = (7 : ZMod 2147483647) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1 * (7 : ZMod 2147483647) ^ 1 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h7 : (7 : ZMod 2147483647) ^ (7 : ℕ) = 823543 := calc
    _ = (7 : ZMod 2147483647) ^ (3 + 3 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 3 * (7 : ZMod 2147483647) ^ 3 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h15 : (7 : ZMod 2147483647) ^ (15 : ℕ) = 1622650073 := calc
    _ = (7 : ZMod 2147483647) ^ (7 + 7 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 7 * (7 : ZMod 2147483647) ^ 7 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7] <;> rfl
  have h31 : (7 : ZMod 2147483647) ^ (31 : ℕ) = 1143995257 := calc
    _ = (7 : ZMod 2147483647) ^ (15 + 15 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 15 * (7 : ZMod 2147483647) ^ 15 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h15] <;> rfl
  have h63 : (7 : ZMod 2147483647) ^ (63 : ℕ) = 343201429 := calc
    _ = (7 : ZMod 2147483647) ^ (31 + 31 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 31 * (7 : ZMod 2147483647) ^ 31 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h31] <;> rfl
  have h127 : (7 : ZMod 2147483647) ^ (127 : ℕ) = 992518913 := calc
    _ = (7 : ZMod 2147483647) ^ (63 + 63 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 63 * (7 : ZMod 2147483647) ^ 63 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h63] <;> rfl
  have h255 : (7 : ZMod 2147483647) ^ (255 : ℕ) = 1646035001 := calc
    _ = (7 : ZMod 2147483647) ^ (127 + 127 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 127 * (7 : ZMod 2147483647) ^ 127 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h127] <;> rfl
  have h511 : (7 : ZMod 2147483647) ^ (511 : ℕ) = 591463338 := calc
    _ = (7 : ZMod 2147483647) ^ (255 + 255 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 255 * (7 : ZMod 2147483647) ^ 255 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h255] <;> rfl
  have h1023 : (7 : ZMod 2147483647) ^ (1023 : ℕ) = 782353259 := calc
    _ = (7 : ZMod 2147483647) ^ (511 + 511 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 511 * (7 : ZMod 2147483647) ^ 511 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h511] <;> rfl
  have h2047 : (7 : ZMod 2147483647) ^ (2047 : ℕ) = 1329249609 := calc
    _ = (7 : ZMod 2147483647) ^ (1023 + 1023 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1023 * (7 : ZMod 2147483647) ^ 1023 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1023] <;> rfl
  have h4095 : (7 : ZMod 2147483647) ^ (4095 : ℕ) = 1887985652 := calc
    _ = (7 : ZMod 2147483647) ^ (2047 + 2047 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 2047 * (7 : ZMod 2147483647) ^ 2047 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2047] <;> rfl
  have h8191 : (7 : ZMod 2147483647) ^ (8191 : ℕ) = 1460376695 := calc
    _ = (7 : ZMod 2147483647) ^ (4095 + 4095 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 4095 * (7 : ZMod 2147483647) ^ 4095 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4095] <;> rfl
  have h16383 : (7 : ZMod 2147483647) ^ (16383 : ℕ) = 1990648651 := calc
    _ = (7 : ZMod 2147483647) ^ (8191 + 8191 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 8191 * (7 : ZMod 2147483647) ^ 8191 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8191] <;> rfl
  have h32767 : (7 : ZMod 2147483647) ^ (32767 : ℕ) = 1734770806 := calc
    _ = (7 : ZMod 2147483647) ^ (16383 + 16383 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 16383 * (7 : ZMod 2147483647) ^ 16383 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h16383] <;> rfl
  have h65535 : (7 : ZMod 2147483647) ^ (65535 : ℕ) = 1244035718 := calc
    _ = (7 : ZMod 2147483647) ^ (32767 + 32767 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 32767 * (7 : ZMod 2147483647) ^ 32767 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h32767] <;> rfl
  have h131071 : (7 : ZMod 2147483647) ^ (131071 : ℕ) = 765703075 := calc
    _ = (7 : ZMod 2147483647) ^ (65535 + 65535 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 65535 * (7 : ZMod 2147483647) ^ 65535 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h65535] <;> rfl
  have h262143 : (7 : ZMod 2147483647) ^ (262143 : ℕ) = 1363469869 := calc
    _ = (7 : ZMod 2147483647) ^ (131071 + 131071 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 131071 * (7 : ZMod 2147483647) ^ 131071 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h131071] <;> rfl
  have h524287 : (7 : ZMod 2147483647) ^ (524287 : ℕ) = 1597744691 := calc
    _ = (7 : ZMod 2147483647) ^ (262143 + 262143 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 262143 * (7 : ZMod 2147483647) ^ 262143 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h262143] <;> rfl
  have h1048575 : (7 : ZMod 2147483647) ^ (1048575 : ℕ) = 433311905 := calc
    _ = (7 : ZMod 2147483647) ^ (524287 + 524287 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 524287 * (7 : ZMod 2147483647) ^ 524287 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h524287] <;> rfl
  have h2097151 : (7 : ZMod 2147483647) ^ (2097151 : ℕ) = 1248782549 := calc
    _ = (7 : ZMod 2147483647) ^ (1048575 + 1048575 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1048575 * (7 : ZMod 2147483647) ^ 1048575 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1048575] <;> rfl
  have h4194303 : (7 : ZMod 2147483647) ^ (4194303 : ℕ) = 379819458 := calc
    _ = (7 : ZMod 2147483647) ^ (2097151 + 2097151 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 2097151 * (7 : ZMod 2147483647) ^ 2097151 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2097151] <;> rfl
  have h8388607 : (7 : ZMod 2147483647) ^ (8388607 : ℕ) = 1553672423 := calc
    _ = (7 : ZMod 2147483647) ^ (4194303 + 4194303 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 4194303 * (7 : ZMod 2147483647) ^ 4194303 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4194303] <;> rfl
  have h16777215 : (7 : ZMod 2147483647) ^ (16777215 : ℕ) = 1892905794 := calc
    _ = (7 : ZMod 2147483647) ^ (8388607 + 8388607 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 8388607 * (7 : ZMod 2147483647) ^ 8388607 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8388607] <;> rfl
  have h33554431 : (7 : ZMod 2147483647) ^ (33554431 : ℕ) = 1526357038 := calc
    _ = (7 : ZMod 2147483647) ^ (16777215 + 16777215 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 16777215 * (7 : ZMod 2147483647) ^ 16777215 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h16777215] <;> rfl
  have h67108863 : (7 : ZMod 2147483647) ^ (67108863 : ℕ) = 1508215062 := calc
    _ = (7 : ZMod 2147483647) ^ (33554431 + 33554431 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 33554431 * (7 : ZMod 2147483647) ^ 33554431 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h33554431] <;> rfl
  have h134217727 : (7 : ZMod 2147483647) ^ (134217727 : ℕ) = 424903933 := calc
    _ = (7 : ZMod 2147483647) ^ (67108863 + 67108863 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 67108863 * (7 : ZMod 2147483647) ^ 67108863 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h67108863] <;> rfl
  have h268435455 : (7 : ZMod 2147483647) ^ (268435455 : ℕ) = 286198620 := calc
    _ = (7 : ZMod 2147483647) ^ (134217727 + 134217727 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 134217727 * (7 : ZMod 2147483647) ^ 134217727 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h134217727] <;> rfl
  have h536870911 : (7 : ZMod 2147483647) ^ (536870911 : ℕ) = 1827226863 := calc
    _ = (7 : ZMod 2147483647) ^ (268435455 + 268435455 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 268435455 * (7 : ZMod 2147483647) ^ 268435455 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h268435455] <;> rfl
  have h1073741823 : (7 : ZMod 2147483647) ^ (1073741823 : ℕ) = 2147483646 := calc
    _ = (7 : ZMod 2147483647) ^ (536870911 + 536870911 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 536870911 * (7 : ZMod 2147483647) ^ 536870911 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h536870911] <;> rfl
  have h2147483646 : (7 : ZMod 2147483647) ^ (2147483646 : ℕ) = 1 := calc
    _ = (7 : ZMod 2147483647) ^ (1073741823 + 1073741823 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1073741823 * (7 : ZMod 2147483647) ^ 1073741823 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1073741823] <;> rfl
  exact h2147483646

private theorem mod_2147483647_1073741823 : (7 : ZMod 2147483647) ^ (1073741823 : ℕ) = 2147483646 := by
  have h1 : (7 : ZMod 2147483647) ^ (1 : ℕ) = 7 := rfl
  have h3 : (7 : ZMod 2147483647) ^ (3 : ℕ) = 343 := calc
    _ = (7 : ZMod 2147483647) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1 * (7 : ZMod 2147483647) ^ 1 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h7 : (7 : ZMod 2147483647) ^ (7 : ℕ) = 823543 := calc
    _ = (7 : ZMod 2147483647) ^ (3 + 3 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 3 * (7 : ZMod 2147483647) ^ 3 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h15 : (7 : ZMod 2147483647) ^ (15 : ℕ) = 1622650073 := calc
    _ = (7 : ZMod 2147483647) ^ (7 + 7 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 7 * (7 : ZMod 2147483647) ^ 7 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7] <;> rfl
  have h31 : (7 : ZMod 2147483647) ^ (31 : ℕ) = 1143995257 := calc
    _ = (7 : ZMod 2147483647) ^ (15 + 15 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 15 * (7 : ZMod 2147483647) ^ 15 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h15] <;> rfl
  have h63 : (7 : ZMod 2147483647) ^ (63 : ℕ) = 343201429 := calc
    _ = (7 : ZMod 2147483647) ^ (31 + 31 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 31 * (7 : ZMod 2147483647) ^ 31 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h31] <;> rfl
  have h127 : (7 : ZMod 2147483647) ^ (127 : ℕ) = 992518913 := calc
    _ = (7 : ZMod 2147483647) ^ (63 + 63 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 63 * (7 : ZMod 2147483647) ^ 63 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h63] <;> rfl
  have h255 : (7 : ZMod 2147483647) ^ (255 : ℕ) = 1646035001 := calc
    _ = (7 : ZMod 2147483647) ^ (127 + 127 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 127 * (7 : ZMod 2147483647) ^ 127 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h127] <;> rfl
  have h511 : (7 : ZMod 2147483647) ^ (511 : ℕ) = 591463338 := calc
    _ = (7 : ZMod 2147483647) ^ (255 + 255 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 255 * (7 : ZMod 2147483647) ^ 255 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h255] <;> rfl
  have h1023 : (7 : ZMod 2147483647) ^ (1023 : ℕ) = 782353259 := calc
    _ = (7 : ZMod 2147483647) ^ (511 + 511 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 511 * (7 : ZMod 2147483647) ^ 511 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h511] <;> rfl
  have h2047 : (7 : ZMod 2147483647) ^ (2047 : ℕ) = 1329249609 := calc
    _ = (7 : ZMod 2147483647) ^ (1023 + 1023 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1023 * (7 : ZMod 2147483647) ^ 1023 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1023] <;> rfl
  have h4095 : (7 : ZMod 2147483647) ^ (4095 : ℕ) = 1887985652 := calc
    _ = (7 : ZMod 2147483647) ^ (2047 + 2047 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 2047 * (7 : ZMod 2147483647) ^ 2047 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2047] <;> rfl
  have h8191 : (7 : ZMod 2147483647) ^ (8191 : ℕ) = 1460376695 := calc
    _ = (7 : ZMod 2147483647) ^ (4095 + 4095 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 4095 * (7 : ZMod 2147483647) ^ 4095 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4095] <;> rfl
  have h16383 : (7 : ZMod 2147483647) ^ (16383 : ℕ) = 1990648651 := calc
    _ = (7 : ZMod 2147483647) ^ (8191 + 8191 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 8191 * (7 : ZMod 2147483647) ^ 8191 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8191] <;> rfl
  have h32767 : (7 : ZMod 2147483647) ^ (32767 : ℕ) = 1734770806 := calc
    _ = (7 : ZMod 2147483647) ^ (16383 + 16383 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 16383 * (7 : ZMod 2147483647) ^ 16383 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h16383] <;> rfl
  have h65535 : (7 : ZMod 2147483647) ^ (65535 : ℕ) = 1244035718 := calc
    _ = (7 : ZMod 2147483647) ^ (32767 + 32767 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 32767 * (7 : ZMod 2147483647) ^ 32767 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h32767] <;> rfl
  have h131071 : (7 : ZMod 2147483647) ^ (131071 : ℕ) = 765703075 := calc
    _ = (7 : ZMod 2147483647) ^ (65535 + 65535 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 65535 * (7 : ZMod 2147483647) ^ 65535 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h65535] <;> rfl
  have h262143 : (7 : ZMod 2147483647) ^ (262143 : ℕ) = 1363469869 := calc
    _ = (7 : ZMod 2147483647) ^ (131071 + 131071 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 131071 * (7 : ZMod 2147483647) ^ 131071 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h131071] <;> rfl
  have h524287 : (7 : ZMod 2147483647) ^ (524287 : ℕ) = 1597744691 := calc
    _ = (7 : ZMod 2147483647) ^ (262143 + 262143 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 262143 * (7 : ZMod 2147483647) ^ 262143 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h262143] <;> rfl
  have h1048575 : (7 : ZMod 2147483647) ^ (1048575 : ℕ) = 433311905 := calc
    _ = (7 : ZMod 2147483647) ^ (524287 + 524287 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 524287 * (7 : ZMod 2147483647) ^ 524287 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h524287] <;> rfl
  have h2097151 : (7 : ZMod 2147483647) ^ (2097151 : ℕ) = 1248782549 := calc
    _ = (7 : ZMod 2147483647) ^ (1048575 + 1048575 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1048575 * (7 : ZMod 2147483647) ^ 1048575 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1048575] <;> rfl
  have h4194303 : (7 : ZMod 2147483647) ^ (4194303 : ℕ) = 379819458 := calc
    _ = (7 : ZMod 2147483647) ^ (2097151 + 2097151 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 2097151 * (7 : ZMod 2147483647) ^ 2097151 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2097151] <;> rfl
  have h8388607 : (7 : ZMod 2147483647) ^ (8388607 : ℕ) = 1553672423 := calc
    _ = (7 : ZMod 2147483647) ^ (4194303 + 4194303 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 4194303 * (7 : ZMod 2147483647) ^ 4194303 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4194303] <;> rfl
  have h16777215 : (7 : ZMod 2147483647) ^ (16777215 : ℕ) = 1892905794 := calc
    _ = (7 : ZMod 2147483647) ^ (8388607 + 8388607 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 8388607 * (7 : ZMod 2147483647) ^ 8388607 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8388607] <;> rfl
  have h33554431 : (7 : ZMod 2147483647) ^ (33554431 : ℕ) = 1526357038 := calc
    _ = (7 : ZMod 2147483647) ^ (16777215 + 16777215 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 16777215 * (7 : ZMod 2147483647) ^ 16777215 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h16777215] <;> rfl
  have h67108863 : (7 : ZMod 2147483647) ^ (67108863 : ℕ) = 1508215062 := calc
    _ = (7 : ZMod 2147483647) ^ (33554431 + 33554431 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 33554431 * (7 : ZMod 2147483647) ^ 33554431 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h33554431] <;> rfl
  have h134217727 : (7 : ZMod 2147483647) ^ (134217727 : ℕ) = 424903933 := calc
    _ = (7 : ZMod 2147483647) ^ (67108863 + 67108863 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 67108863 * (7 : ZMod 2147483647) ^ 67108863 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h67108863] <;> rfl
  have h268435455 : (7 : ZMod 2147483647) ^ (268435455 : ℕ) = 286198620 := calc
    _ = (7 : ZMod 2147483647) ^ (134217727 + 134217727 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 134217727 * (7 : ZMod 2147483647) ^ 134217727 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h134217727] <;> rfl
  have h536870911 : (7 : ZMod 2147483647) ^ (536870911 : ℕ) = 1827226863 := calc
    _ = (7 : ZMod 2147483647) ^ (268435455 + 268435455 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 268435455 * (7 : ZMod 2147483647) ^ 268435455 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h268435455] <;> rfl
  have h1073741823 : (7 : ZMod 2147483647) ^ (1073741823 : ℕ) = 2147483646 := calc
    _ = (7 : ZMod 2147483647) ^ (536870911 + 536870911 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 536870911 * (7 : ZMod 2147483647) ^ 536870911 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h536870911] <;> rfl
  exact h1073741823

private theorem mod_2147483647_715827882 : (7 : ZMod 2147483647) ^ (715827882 : ℕ) = 1513477735 := by
  have h1 : (7 : ZMod 2147483647) ^ (1 : ℕ) = 7 := rfl
  have h2 : (7 : ZMod 2147483647) ^ (2 : ℕ) = 49 := calc
    _ = (7 : ZMod 2147483647) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1 * (7 : ZMod 2147483647) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h5 : (7 : ZMod 2147483647) ^ (5 : ℕ) = 16807 := calc
    _ = (7 : ZMod 2147483647) ^ (2 + 2 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 2 * (7 : ZMod 2147483647) ^ 2 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h10 : (7 : ZMod 2147483647) ^ (10 : ℕ) = 282475249 := calc
    _ = (7 : ZMod 2147483647) ^ (5 + 5 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 5 * (7 : ZMod 2147483647) ^ 5 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5] <;> rfl
  have h21 : (7 : ZMod 2147483647) ^ (21 : ℕ) = 452154665 := calc
    _ = (7 : ZMod 2147483647) ^ (10 + 10 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 10 * (7 : ZMod 2147483647) ^ 10 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10] <;> rfl
  have h42 : (7 : ZMod 2147483647) ^ (42 : ℕ) = 567732671 := calc
    _ = (7 : ZMod 2147483647) ^ (21 + 21 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 21 * (7 : ZMod 2147483647) ^ 21 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21] <;> rfl
  have h85 : (7 : ZMod 2147483647) ^ (85 : ℕ) = 1441282327 := calc
    _ = (7 : ZMod 2147483647) ^ (42 + 42 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 42 * (7 : ZMod 2147483647) ^ 42 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h42] <;> rfl
  have h170 : (7 : ZMod 2147483647) ^ (170 : ℕ) = 101929267 := calc
    _ = (7 : ZMod 2147483647) ^ (85 + 85 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 85 * (7 : ZMod 2147483647) ^ 85 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h85] <;> rfl
  have h341 : (7 : ZMod 2147483647) ^ (341 : ℕ) = 1363931856 := calc
    _ = (7 : ZMod 2147483647) ^ (170 + 170 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 170 * (7 : ZMod 2147483647) ^ 170 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h170] <;> rfl
  have h682 : (7 : ZMod 2147483647) ^ (682 : ℕ) = 2144351583 := calc
    _ = (7 : ZMod 2147483647) ^ (341 + 341 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 341 * (7 : ZMod 2147483647) ^ 341 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h341] <;> rfl
  have h1365 : (7 : ZMod 2147483647) ^ (1365 : ℕ) = 837204200 := calc
    _ = (7 : ZMod 2147483647) ^ (682 + 682 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 682 * (7 : ZMod 2147483647) ^ 682 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h682] <;> rfl
  have h2730 : (7 : ZMod 2147483647) ^ (2730 : ℕ) = 702715827 := calc
    _ = (7 : ZMod 2147483647) ^ (1365 + 1365 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1365 * (7 : ZMod 2147483647) ^ 1365 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1365] <;> rfl
  have h5461 : (7 : ZMod 2147483647) ^ (5461 : ℕ) = 394635849 := calc
    _ = (7 : ZMod 2147483647) ^ (2730 + 2730 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 2730 * (7 : ZMod 2147483647) ^ 2730 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2730] <;> rfl
  have h10922 : (7 : ZMod 2147483647) ^ (10922 : ℕ) = 57777560 := calc
    _ = (7 : ZMod 2147483647) ^ (5461 + 5461 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 5461 * (7 : ZMod 2147483647) ^ 5461 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5461] <;> rfl
  have h21845 : (7 : ZMod 2147483647) ^ (21845 : ℕ) = 2031128932 := calc
    _ = (7 : ZMod 2147483647) ^ (10922 + 10922 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 10922 * (7 : ZMod 2147483647) ^ 10922 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10922] <;> rfl
  have h43690 : (7 : ZMod 2147483647) ^ (43690 : ℕ) = 2039727126 := calc
    _ = (7 : ZMod 2147483647) ^ (21845 + 21845 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 21845 * (7 : ZMod 2147483647) ^ 21845 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21845] <;> rfl
  have h87381 : (7 : ZMod 2147483647) ^ (87381 : ℕ) = 814620268 := calc
    _ = (7 : ZMod 2147483647) ^ (43690 + 43690 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 43690 * (7 : ZMod 2147483647) ^ 43690 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h43690] <;> rfl
  have h174762 : (7 : ZMod 2147483647) ^ (174762 : ℕ) = 1440264748 := calc
    _ = (7 : ZMod 2147483647) ^ (87381 + 87381 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 87381 * (7 : ZMod 2147483647) ^ 87381 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h87381] <;> rfl
  have h349525 : (7 : ZMod 2147483647) ^ (349525 : ℕ) = 651109724 := calc
    _ = (7 : ZMod 2147483647) ^ (174762 + 174762 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 174762 * (7 : ZMod 2147483647) ^ 174762 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h174762] <;> rfl
  have h699050 : (7 : ZMod 2147483647) ^ (699050 : ℕ) = 1275070073 := calc
    _ = (7 : ZMod 2147483647) ^ (349525 + 349525 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 349525 * (7 : ZMod 2147483647) ^ 349525 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h349525] <;> rfl
  have h1398101 : (7 : ZMod 2147483647) ^ (1398101 : ℕ) = 621115943 := calc
    _ = (7 : ZMod 2147483647) ^ (699050 + 699050 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 699050 * (7 : ZMod 2147483647) ^ 699050 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h699050] <;> rfl
  have h2796202 : (7 : ZMod 2147483647) ^ (2796202 : ℕ) = 1350851787 := calc
    _ = (7 : ZMod 2147483647) ^ (1398101 + 1398101 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1398101 * (7 : ZMod 2147483647) ^ 1398101 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1398101] <;> rfl
  have h5592405 : (7 : ZMod 2147483647) ^ (5592405 : ℕ) = 1197713631 := calc
    _ = (7 : ZMod 2147483647) ^ (2796202 + 2796202 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 2796202 * (7 : ZMod 2147483647) ^ 2796202 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2796202] <;> rfl
  have h11184810 : (7 : ZMod 2147483647) ^ (11184810 : ℕ) = 1706053424 := calc
    _ = (7 : ZMod 2147483647) ^ (5592405 + 5592405 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 5592405 * (7 : ZMod 2147483647) ^ 5592405 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5592405] <;> rfl
  have h22369621 : (7 : ZMod 2147483647) ^ (22369621 : ℕ) = 787934656 := calc
    _ = (7 : ZMod 2147483647) ^ (11184810 + 11184810 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 11184810 * (7 : ZMod 2147483647) ^ 11184810 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h11184810] <;> rfl
  have h44739242 : (7 : ZMod 2147483647) ^ (44739242 : ℕ) = 1527277373 := calc
    _ = (7 : ZMod 2147483647) ^ (22369621 + 22369621 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 22369621 * (7 : ZMod 2147483647) ^ 22369621 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h22369621] <;> rfl
  have h89478485 : (7 : ZMod 2147483647) ^ (89478485 : ℕ) = 626042666 := calc
    _ = (7 : ZMod 2147483647) ^ (44739242 + 44739242 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 44739242 * (7 : ZMod 2147483647) ^ 44739242 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h44739242] <;> rfl
  have h178956970 : (7 : ZMod 2147483647) ^ (178956970 : ℕ) = 373859930 := calc
    _ = (7 : ZMod 2147483647) ^ (89478485 + 89478485 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 89478485 * (7 : ZMod 2147483647) ^ 89478485 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h89478485] <;> rfl
  have h357913941 : (7 : ZMod 2147483647) ^ (357913941 : ℕ) = 1513477736 := calc
    _ = (7 : ZMod 2147483647) ^ (178956970 + 178956970 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 178956970 * (7 : ZMod 2147483647) ^ 178956970 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h178956970] <;> rfl
  have h715827882 : (7 : ZMod 2147483647) ^ (715827882 : ℕ) = 1513477735 := calc
    _ = (7 : ZMod 2147483647) ^ (357913941 + 357913941 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 357913941 * (7 : ZMod 2147483647) ^ 357913941 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h357913941] <;> rfl
  exact h715827882

private theorem mod_2147483647_306783378 : (7 : ZMod 2147483647) ^ (306783378 : ℕ) = 1205362885 := by
  have h1 : (7 : ZMod 2147483647) ^ (1 : ℕ) = 7 := rfl
  have h2 : (7 : ZMod 2147483647) ^ (2 : ℕ) = 49 := calc
    _ = (7 : ZMod 2147483647) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1 * (7 : ZMod 2147483647) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h4 : (7 : ZMod 2147483647) ^ (4 : ℕ) = 2401 := calc
    _ = (7 : ZMod 2147483647) ^ (2 + 2 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 2 * (7 : ZMod 2147483647) ^ 2 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h9 : (7 : ZMod 2147483647) ^ (9 : ℕ) = 40353607 := calc
    _ = (7 : ZMod 2147483647) ^ (4 + 4 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 4 * (7 : ZMod 2147483647) ^ 4 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4] <;> rfl
  have h18 : (7 : ZMod 2147483647) ^ (18 : ℕ) = 370710466 := calc
    _ = (7 : ZMod 2147483647) ^ (9 + 9 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 9 * (7 : ZMod 2147483647) ^ 9 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h9] <;> rfl
  have h36 : (7 : ZMod 2147483647) ^ (36 : ℕ) = 707192808 := calc
    _ = (7 : ZMod 2147483647) ^ (18 + 18 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 18 * (7 : ZMod 2147483647) ^ 18 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h18] <;> rfl
  have h73 : (7 : ZMod 2147483647) ^ (73 : ℕ) = 1843043289 := calc
    _ = (7 : ZMod 2147483647) ^ (36 + 36 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 36 * (7 : ZMod 2147483647) ^ 36 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h36] <;> rfl
  have h146 : (7 : ZMod 2147483647) ^ (146 : ℕ) = 1958495418 := calc
    _ = (7 : ZMod 2147483647) ^ (73 + 73 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 73 * (7 : ZMod 2147483647) ^ 73 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h73] <;> rfl
  have h292 : (7 : ZMod 2147483647) ^ (292 : ℕ) = 2115610783 := calc
    _ = (7 : ZMod 2147483647) ^ (146 + 146 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 146 * (7 : ZMod 2147483647) ^ 146 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h146] <;> rfl
  have h585 : (7 : ZMod 2147483647) ^ (585 : ℕ) = 343098142 := calc
    _ = (7 : ZMod 2147483647) ^ (292 + 292 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 292 * (7 : ZMod 2147483647) ^ 292 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h292] <;> rfl
  have h1170 : (7 : ZMod 2147483647) ^ (1170 : ℕ) = 298918984 := calc
    _ = (7 : ZMod 2147483647) ^ (585 + 585 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 585 * (7 : ZMod 2147483647) ^ 585 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h585] <;> rfl
  have h2340 : (7 : ZMod 2147483647) ^ (2340 : ℕ) = 1429157787 := calc
    _ = (7 : ZMod 2147483647) ^ (1170 + 1170 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1170 * (7 : ZMod 2147483647) ^ 1170 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1170] <;> rfl
  have h4681 : (7 : ZMod 2147483647) ^ (4681 : ℕ) = 1338456531 := calc
    _ = (7 : ZMod 2147483647) ^ (2340 + 2340 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 2340 * (7 : ZMod 2147483647) ^ 2340 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2340] <;> rfl
  have h9362 : (7 : ZMod 2147483647) ^ (9362 : ℕ) = 1590871391 := calc
    _ = (7 : ZMod 2147483647) ^ (4681 + 4681 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 4681 * (7 : ZMod 2147483647) ^ 4681 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4681] <;> rfl
  have h18724 : (7 : ZMod 2147483647) ^ (18724 : ℕ) = 1917208117 := calc
    _ = (7 : ZMod 2147483647) ^ (9362 + 9362 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 9362 * (7 : ZMod 2147483647) ^ 9362 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h9362] <;> rfl
  have h37449 : (7 : ZMod 2147483647) ^ (37449 : ℕ) = 2144369227 := calc
    _ = (7 : ZMod 2147483647) ^ (18724 + 18724 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 18724 * (7 : ZMod 2147483647) ^ 18724 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h18724] <;> rfl
  have h74898 : (7 : ZMod 2147483647) ^ (74898 : ℕ) = 1575786548 := calc
    _ = (7 : ZMod 2147483647) ^ (37449 + 37449 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 37449 * (7 : ZMod 2147483647) ^ 37449 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h37449] <;> rfl
  have h149796 : (7 : ZMod 2147483647) ^ (149796 : ℕ) = 122244366 := calc
    _ = (7 : ZMod 2147483647) ^ (74898 + 74898 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 74898 * (7 : ZMod 2147483647) ^ 74898 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h74898] <;> rfl
  have h299593 : (7 : ZMod 2147483647) ^ (299593 : ℕ) = 522534449 := calc
    _ = (7 : ZMod 2147483647) ^ (149796 + 149796 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 149796 * (7 : ZMod 2147483647) ^ 149796 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h149796] <;> rfl
  have h599186 : (7 : ZMod 2147483647) ^ (599186 : ℕ) = 1859770966 := calc
    _ = (7 : ZMod 2147483647) ^ (299593 + 299593 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 299593 * (7 : ZMod 2147483647) ^ 299593 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h299593] <;> rfl
  have h1198372 : (7 : ZMod 2147483647) ^ (1198372 : ℕ) = 671250160 := calc
    _ = (7 : ZMod 2147483647) ^ (599186 + 599186 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 599186 * (7 : ZMod 2147483647) ^ 599186 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h599186] <;> rfl
  have h2396745 : (7 : ZMod 2147483647) ^ (2396745 : ℕ) = 1553575855 := calc
    _ = (7 : ZMod 2147483647) ^ (1198372 + 1198372 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1198372 * (7 : ZMod 2147483647) ^ 1198372 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1198372] <;> rfl
  have h4793490 : (7 : ZMod 2147483647) ^ (4793490 : ℕ) = 45899444 := calc
    _ = (7 : ZMod 2147483647) ^ (2396745 + 2396745 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 2396745 * (7 : ZMod 2147483647) ^ 2396745 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2396745] <;> rfl
  have h9586980 : (7 : ZMod 2147483647) ^ (9586980 : ℕ) = 192390844 := calc
    _ = (7 : ZMod 2147483647) ^ (4793490 + 4793490 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 4793490 * (7 : ZMod 2147483647) ^ 4793490 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4793490] <;> rfl
  have h19173961 : (7 : ZMod 2147483647) ^ (19173961 : ℕ) = 718502392 := calc
    _ = (7 : ZMod 2147483647) ^ (9586980 + 9586980 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 9586980 * (7 : ZMod 2147483647) ^ 9586980 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h9586980] <;> rfl
  have h38347922 : (7 : ZMod 2147483647) ^ (38347922 : ℕ) = 926975407 := calc
    _ = (7 : ZMod 2147483647) ^ (19173961 + 19173961 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 19173961 * (7 : ZMod 2147483647) ^ 19173961 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h19173961] <;> rfl
  have h76695844 : (7 : ZMod 2147483647) ^ (76695844 : ℕ) = 1730732297 := calc
    _ = (7 : ZMod 2147483647) ^ (38347922 + 38347922 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 38347922 * (7 : ZMod 2147483647) ^ 38347922 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h38347922] <;> rfl
  have h153391689 : (7 : ZMod 2147483647) ^ (153391689 : ℕ) = 610312904 := calc
    _ = (7 : ZMod 2147483647) ^ (76695844 + 76695844 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 76695844 * (7 : ZMod 2147483647) ^ 76695844 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h76695844] <;> rfl
  have h306783378 : (7 : ZMod 2147483647) ^ (306783378 : ℕ) = 1205362885 := calc
    _ = (7 : ZMod 2147483647) ^ (153391689 + 153391689 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 153391689 * (7 : ZMod 2147483647) ^ 153391689 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h153391689] <;> rfl
  exact h306783378

private theorem mod_2147483647_195225786 : (7 : ZMod 2147483647) ^ (195225786 : ℕ) = 1969212174 := by
  have h1 : (7 : ZMod 2147483647) ^ (1 : ℕ) = 7 := rfl
  have h2 : (7 : ZMod 2147483647) ^ (2 : ℕ) = 49 := calc
    _ = (7 : ZMod 2147483647) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1 * (7 : ZMod 2147483647) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h5 : (7 : ZMod 2147483647) ^ (5 : ℕ) = 16807 := calc
    _ = (7 : ZMod 2147483647) ^ (2 + 2 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 2 * (7 : ZMod 2147483647) ^ 2 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h11 : (7 : ZMod 2147483647) ^ (11 : ℕ) = 1977326743 := calc
    _ = (7 : ZMod 2147483647) ^ (5 + 5 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 5 * (7 : ZMod 2147483647) ^ 5 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5] <;> rfl
  have h23 : (7 : ZMod 2147483647) ^ (23 : ℕ) = 680742115 := calc
    _ = (7 : ZMod 2147483647) ^ (11 + 11 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 11 * (7 : ZMod 2147483647) ^ 11 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h11] <;> rfl
  have h46 : (7 : ZMod 2147483647) ^ (46 : ℕ) = 1621510873 := calc
    _ = (7 : ZMod 2147483647) ^ (23 + 23 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 23 * (7 : ZMod 2147483647) ^ 23 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h23] <;> rfl
  have h93 : (7 : ZMod 2147483647) ^ (93 : ℕ) = 1375415753 := calc
    _ = (7 : ZMod 2147483647) ^ (46 + 46 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 46 * (7 : ZMod 2147483647) ^ 46 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h46] <;> rfl
  have h186 : (7 : ZMod 2147483647) ^ (186 : ℕ) = 920132265 := calc
    _ = (7 : ZMod 2147483647) ^ (93 + 93 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 93 * (7 : ZMod 2147483647) ^ 93 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h93] <;> rfl
  have h372 : (7 : ZMod 2147483647) ^ (372 : ℕ) = 1668712169 := calc
    _ = (7 : ZMod 2147483647) ^ (186 + 186 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 186 * (7 : ZMod 2147483647) ^ 186 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h186] <;> rfl
  have h744 : (7 : ZMod 2147483647) ^ (744 : ℕ) = 690914947 := calc
    _ = (7 : ZMod 2147483647) ^ (372 + 372 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 372 * (7 : ZMod 2147483647) ^ 372 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h372] <;> rfl
  have h1489 : (7 : ZMod 2147483647) ^ (1489 : ℕ) = 1728637651 := calc
    _ = (7 : ZMod 2147483647) ^ (744 + 744 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 744 * (7 : ZMod 2147483647) ^ 744 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h744] <;> rfl
  have h2978 : (7 : ZMod 2147483647) ^ (2978 : ℕ) = 562480244 := calc
    _ = (7 : ZMod 2147483647) ^ (1489 + 1489 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1489 * (7 : ZMod 2147483647) ^ 1489 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1489] <;> rfl
  have h5957 : (7 : ZMod 2147483647) ^ (5957 : ℕ) = 1456807490 := calc
    _ = (7 : ZMod 2147483647) ^ (2978 + 2978 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 2978 * (7 : ZMod 2147483647) ^ 2978 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2978] <;> rfl
  have h11915 : (7 : ZMod 2147483647) ^ (11915 : ℕ) = 304813979 := calc
    _ = (7 : ZMod 2147483647) ^ (5957 + 5957 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 5957 * (7 : ZMod 2147483647) ^ 5957 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5957] <;> rfl
  have h23831 : (7 : ZMod 2147483647) ^ (23831 : ℕ) = 935838453 := calc
    _ = (7 : ZMod 2147483647) ^ (11915 + 11915 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 11915 * (7 : ZMod 2147483647) ^ 11915 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h11915] <;> rfl
  have h47662 : (7 : ZMod 2147483647) ^ (47662 : ℕ) = 195895749 := calc
    _ = (7 : ZMod 2147483647) ^ (23831 + 23831 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 23831 * (7 : ZMod 2147483647) ^ 23831 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h23831] <;> rfl
  have h95325 : (7 : ZMod 2147483647) ^ (95325 : ℕ) = 644964109 := calc
    _ = (7 : ZMod 2147483647) ^ (47662 + 47662 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 47662 * (7 : ZMod 2147483647) ^ 47662 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h47662] <;> rfl
  have h190650 : (7 : ZMod 2147483647) ^ (190650 : ℕ) = 1951423362 := calc
    _ = (7 : ZMod 2147483647) ^ (95325 + 95325 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 95325 * (7 : ZMod 2147483647) ^ 95325 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h95325] <;> rfl
  have h381300 : (7 : ZMod 2147483647) ^ (381300 : ℕ) = 195528275 := calc
    _ = (7 : ZMod 2147483647) ^ (190650 + 190650 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 190650 * (7 : ZMod 2147483647) ^ 190650 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h190650] <;> rfl
  have h762600 : (7 : ZMod 2147483647) ^ (762600 : ℕ) = 701801792 := calc
    _ = (7 : ZMod 2147483647) ^ (381300 + 381300 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 381300 * (7 : ZMod 2147483647) ^ 381300 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h381300] <;> rfl
  have h1525201 : (7 : ZMod 2147483647) ^ (1525201 : ℕ) = 677522921 := calc
    _ = (7 : ZMod 2147483647) ^ (762600 + 762600 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 762600 * (7 : ZMod 2147483647) ^ 762600 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h762600] <;> rfl
  have h3050402 : (7 : ZMod 2147483647) ^ (3050402 : ℕ) = 190670353 := calc
    _ = (7 : ZMod 2147483647) ^ (1525201 + 1525201 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1525201 * (7 : ZMod 2147483647) ^ 1525201 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1525201] <;> rfl
  have h6100805 : (7 : ZMod 2147483647) ^ (6100805 : ℕ) = 2019628993 := calc
    _ = (7 : ZMod 2147483647) ^ (3050402 + 3050402 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 3050402 * (7 : ZMod 2147483647) ^ 3050402 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3050402] <;> rfl
  have h12201611 : (7 : ZMod 2147483647) ^ (12201611 : ℕ) = 968366044 := calc
    _ = (7 : ZMod 2147483647) ^ (6100805 + 6100805 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 6100805 * (7 : ZMod 2147483647) ^ 6100805 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h6100805] <;> rfl
  have h24403223 : (7 : ZMod 2147483647) ^ (24403223 : ℕ) = 595711377 := calc
    _ = (7 : ZMod 2147483647) ^ (12201611 + 12201611 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 12201611 * (7 : ZMod 2147483647) ^ 12201611 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h12201611] <;> rfl
  have h48806446 : (7 : ZMod 2147483647) ^ (48806446 : ℕ) = 505815198 := calc
    _ = (7 : ZMod 2147483647) ^ (24403223 + 24403223 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 24403223 * (7 : ZMod 2147483647) ^ 24403223 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h24403223] <;> rfl
  have h97612893 : (7 : ZMod 2147483647) ^ (97612893 : ℕ) = 1327797538 := calc
    _ = (7 : ZMod 2147483647) ^ (48806446 + 48806446 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 48806446 * (7 : ZMod 2147483647) ^ 48806446 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h48806446] <;> rfl
  have h195225786 : (7 : ZMod 2147483647) ^ (195225786 : ℕ) = 1969212174 := calc
    _ = (7 : ZMod 2147483647) ^ (97612893 + 97612893 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 97612893 * (7 : ZMod 2147483647) ^ 97612893 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h97612893] <;> rfl
  exact h195225786

private theorem mod_2147483647_69273666 : (7 : ZMod 2147483647) ^ (69273666 : ℕ) = 512 := by
  have h1 : (7 : ZMod 2147483647) ^ (1 : ℕ) = 7 := rfl
  have h2 : (7 : ZMod 2147483647) ^ (2 : ℕ) = 49 := calc
    _ = (7 : ZMod 2147483647) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1 * (7 : ZMod 2147483647) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h4 : (7 : ZMod 2147483647) ^ (4 : ℕ) = 2401 := calc
    _ = (7 : ZMod 2147483647) ^ (2 + 2 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 2 * (7 : ZMod 2147483647) ^ 2 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h8 : (7 : ZMod 2147483647) ^ (8 : ℕ) = 5764801 := calc
    _ = (7 : ZMod 2147483647) ^ (4 + 4 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 4 * (7 : ZMod 2147483647) ^ 4 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4] <;> rfl
  have h16 : (7 : ZMod 2147483647) ^ (16 : ℕ) = 621132276 := calc
    _ = (7 : ZMod 2147483647) ^ (8 + 8 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 8 * (7 : ZMod 2147483647) ^ 8 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8] <;> rfl
  have h33 : (7 : ZMod 2147483647) ^ (33 : ℕ) = 221192771 := calc
    _ = (7 : ZMod 2147483647) ^ (16 + 16 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 16 * (7 : ZMod 2147483647) ^ 16 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h16] <;> rfl
  have h66 : (7 : ZMod 2147483647) ^ (66 : ℕ) = 1753973209 := calc
    _ = (7 : ZMod 2147483647) ^ (33 + 33 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 33 * (7 : ZMod 2147483647) ^ 33 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h33] <;> rfl
  have h132 : (7 : ZMod 2147483647) ^ (132 : ℕ) = 1759884542 := calc
    _ = (7 : ZMod 2147483647) ^ (66 + 66 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 66 * (7 : ZMod 2147483647) ^ 66 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h66] <;> rfl
  have h264 : (7 : ZMod 2147483647) ^ (264 : ℕ) = 72945244 := calc
    _ = (7 : ZMod 2147483647) ^ (132 + 132 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 132 * (7 : ZMod 2147483647) ^ 132 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h132] <;> rfl
  have h528 : (7 : ZMod 2147483647) ^ (528 : ℕ) = 1558970347 := calc
    _ = (7 : ZMod 2147483647) ^ (264 + 264 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 264 * (7 : ZMod 2147483647) ^ 264 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h264] <;> rfl
  have h1057 : (7 : ZMod 2147483647) ^ (1057 : ℕ) = 556445981 := calc
    _ = (7 : ZMod 2147483647) ^ (528 + 528 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 528 * (7 : ZMod 2147483647) ^ 528 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h528] <;> rfl
  have h2114 : (7 : ZMod 2147483647) ^ (2114 : ℕ) = 447033049 := calc
    _ = (7 : ZMod 2147483647) ^ (1057 + 1057 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1057 * (7 : ZMod 2147483647) ^ 1057 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1057] <;> rfl
  have h4228 : (7 : ZMod 2147483647) ^ (4228 : ℕ) = 98083876 := calc
    _ = (7 : ZMod 2147483647) ^ (2114 + 2114 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 2114 * (7 : ZMod 2147483647) ^ 2114 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2114] <;> rfl
  have h8456 : (7 : ZMod 2147483647) ^ (8456 : ℕ) = 1312981133 := calc
    _ = (7 : ZMod 2147483647) ^ (4228 + 4228 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 4228 * (7 : ZMod 2147483647) ^ 4228 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4228] <;> rfl
  have h16912 : (7 : ZMod 2147483647) ^ (16912 : ℕ) = 622492898 := calc
    _ = (7 : ZMod 2147483647) ^ (8456 + 8456 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 8456 * (7 : ZMod 2147483647) ^ 8456 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8456] <;> rfl
  have h33825 : (7 : ZMod 2147483647) ^ (33825 : ℕ) = 1393777757 := calc
    _ = (7 : ZMod 2147483647) ^ (16912 + 16912 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 16912 * (7 : ZMod 2147483647) ^ 16912 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h16912] <;> rfl
  have h67650 : (7 : ZMod 2147483647) ^ (67650 : ℕ) = 1527519359 := calc
    _ = (7 : ZMod 2147483647) ^ (33825 + 33825 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 33825 * (7 : ZMod 2147483647) ^ 33825 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h33825] <;> rfl
  have h135300 : (7 : ZMod 2147483647) ^ (135300 : ℕ) = 1493385978 := calc
    _ = (7 : ZMod 2147483647) ^ (67650 + 67650 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 67650 * (7 : ZMod 2147483647) ^ 67650 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h67650] <;> rfl
  have h270600 : (7 : ZMod 2147483647) ^ (270600 : ℕ) = 893936989 := calc
    _ = (7 : ZMod 2147483647) ^ (135300 + 135300 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 135300 * (7 : ZMod 2147483647) ^ 135300 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h135300] <;> rfl
  have h541200 : (7 : ZMod 2147483647) ^ (541200 : ℕ) = 1151377580 := calc
    _ = (7 : ZMod 2147483647) ^ (270600 + 270600 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 270600 * (7 : ZMod 2147483647) ^ 270600 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h270600] <;> rfl
  have h1082401 : (7 : ZMod 2147483647) ^ (1082401 : ℕ) = 1148475122 := calc
    _ = (7 : ZMod 2147483647) ^ (541200 + 541200 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 541200 * (7 : ZMod 2147483647) ^ 541200 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h541200] <;> rfl
  have h2164802 : (7 : ZMod 2147483647) ^ (2164802 : ℕ) = 494109411 := calc
    _ = (7 : ZMod 2147483647) ^ (1082401 + 1082401 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1082401 * (7 : ZMod 2147483647) ^ 1082401 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1082401] <;> rfl
  have h4329604 : (7 : ZMod 2147483647) ^ (4329604 : ℕ) = 1336153301 := calc
    _ = (7 : ZMod 2147483647) ^ (2164802 + 2164802 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 2164802 * (7 : ZMod 2147483647) ^ 2164802 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2164802] <;> rfl
  have h8659208 : (7 : ZMod 2147483647) ^ (8659208 : ℕ) = 1512527173 := calc
    _ = (7 : ZMod 2147483647) ^ (4329604 + 4329604 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 4329604 * (7 : ZMod 2147483647) ^ 4329604 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4329604] <;> rfl
  have h17318416 : (7 : ZMod 2147483647) ^ (17318416 : ℕ) = 1525432472 := calc
    _ = (7 : ZMod 2147483647) ^ (8659208 + 8659208 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 8659208 * (7 : ZMod 2147483647) ^ 8659208 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8659208] <;> rfl
  have h34636833 : (7 : ZMod 2147483647) ^ (34636833 : ℕ) = 2146435071 := calc
    _ = (7 : ZMod 2147483647) ^ (17318416 + 17318416 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 17318416 * (7 : ZMod 2147483647) ^ 17318416 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h17318416] <;> rfl
  have h69273666 : (7 : ZMod 2147483647) ^ (69273666 : ℕ) = 512 := calc
    _ = (7 : ZMod 2147483647) ^ (34636833 + 34636833 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 34636833 * (7 : ZMod 2147483647) ^ 34636833 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h34636833] <;> rfl
  exact h69273666

private theorem mod_2147483647_14221746 : (7 : ZMod 2147483647) ^ (14221746 : ℕ) = 535044134 := by
  have h1 : (7 : ZMod 2147483647) ^ (1 : ℕ) = 7 := rfl
  have h3 : (7 : ZMod 2147483647) ^ (3 : ℕ) = 343 := calc
    _ = (7 : ZMod 2147483647) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1 * (7 : ZMod 2147483647) ^ 1 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h6 : (7 : ZMod 2147483647) ^ (6 : ℕ) = 117649 := calc
    _ = (7 : ZMod 2147483647) ^ (3 + 3 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 3 * (7 : ZMod 2147483647) ^ 3 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h13 : (7 : ZMod 2147483647) ^ (13 : ℕ) = 252246292 := calc
    _ = (7 : ZMod 2147483647) ^ (6 + 6 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 6 * (7 : ZMod 2147483647) ^ 6 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h6] <;> rfl
  have h27 : (7 : ZMod 2147483647) ^ (27 : ℕ) = 226762748 := calc
    _ = (7 : ZMod 2147483647) ^ (13 + 13 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 13 * (7 : ZMod 2147483647) ^ 13 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h13] <;> rfl
  have h54 : (7 : ZMod 2147483647) ^ (54 : ℕ) = 424435441 := calc
    _ = (7 : ZMod 2147483647) ^ (27 + 27 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 27 * (7 : ZMod 2147483647) ^ 27 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h27] <;> rfl
  have h108 : (7 : ZMod 2147483647) ^ (108 : ℕ) = 424534408 := calc
    _ = (7 : ZMod 2147483647) ^ (54 + 54 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 54 * (7 : ZMod 2147483647) ^ 54 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h54] <;> rfl
  have h217 : (7 : ZMod 2147483647) ^ (217 : ℕ) = 881240612 := calc
    _ = (7 : ZMod 2147483647) ^ (108 + 108 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 108 * (7 : ZMod 2147483647) ^ 108 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h108] <;> rfl
  have h434 : (7 : ZMod 2147483647) ^ (434 : ℕ) = 1146211578 := calc
    _ = (7 : ZMod 2147483647) ^ (217 + 217 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 217 * (7 : ZMod 2147483647) ^ 217 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h217] <;> rfl
  have h868 : (7 : ZMod 2147483647) ^ (868 : ℕ) = 1321894452 := calc
    _ = (7 : ZMod 2147483647) ^ (434 + 434 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 434 * (7 : ZMod 2147483647) ^ 434 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h434] <;> rfl
  have h1736 : (7 : ZMod 2147483647) ^ (1736 : ℕ) = 482929059 := calc
    _ = (7 : ZMod 2147483647) ^ (868 + 868 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 868 * (7 : ZMod 2147483647) ^ 868 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h868] <;> rfl
  have h3472 : (7 : ZMod 2147483647) ^ (3472 : ℕ) = 308494172 := calc
    _ = (7 : ZMod 2147483647) ^ (1736 + 1736 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1736 * (7 : ZMod 2147483647) ^ 1736 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1736] <;> rfl
  have h6944 : (7 : ZMod 2147483647) ^ (6944 : ℕ) = 58367958 := calc
    _ = (7 : ZMod 2147483647) ^ (3472 + 3472 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 3472 * (7 : ZMod 2147483647) ^ 3472 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3472] <;> rfl
  have h13888 : (7 : ZMod 2147483647) ^ (13888 : ℕ) = 1071365083 := calc
    _ = (7 : ZMod 2147483647) ^ (6944 + 6944 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 6944 * (7 : ZMod 2147483647) ^ 6944 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h6944] <;> rfl
  have h27776 : (7 : ZMod 2147483647) ^ (27776 : ℕ) = 1550283642 := calc
    _ = (7 : ZMod 2147483647) ^ (13888 + 13888 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 13888 * (7 : ZMod 2147483647) ^ 13888 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h13888] <;> rfl
  have h55553 : (7 : ZMod 2147483647) ^ (55553 : ℕ) = 80158273 := calc
    _ = (7 : ZMod 2147483647) ^ (27776 + 27776 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 27776 * (7 : ZMod 2147483647) ^ 27776 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h27776] <;> rfl
  have h111107 : (7 : ZMod 2147483647) ^ (111107 : ℕ) = 296267012 := calc
    _ = (7 : ZMod 2147483647) ^ (55553 + 55553 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 55553 * (7 : ZMod 2147483647) ^ 55553 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h55553] <;> rfl
  have h222214 : (7 : ZMod 2147483647) ^ (222214 : ℕ) = 345904204 := calc
    _ = (7 : ZMod 2147483647) ^ (111107 + 111107 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 111107 * (7 : ZMod 2147483647) ^ 111107 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h111107] <;> rfl
  have h444429 : (7 : ZMod 2147483647) ^ (444429 : ℕ) = 590536941 := calc
    _ = (7 : ZMod 2147483647) ^ (222214 + 222214 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 222214 * (7 : ZMod 2147483647) ^ 222214 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h222214] <;> rfl
  have h888859 : (7 : ZMod 2147483647) ^ (888859 : ℕ) = 1428853371 := calc
    _ = (7 : ZMod 2147483647) ^ (444429 + 444429 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 444429 * (7 : ZMod 2147483647) ^ 444429 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h444429] <;> rfl
  have h1777718 : (7 : ZMod 2147483647) ^ (1777718 : ℕ) = 1255612365 := calc
    _ = (7 : ZMod 2147483647) ^ (888859 + 888859 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 888859 * (7 : ZMod 2147483647) ^ 888859 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h888859] <;> rfl
  have h3555436 : (7 : ZMod 2147483647) ^ (3555436 : ℕ) = 504066171 := calc
    _ = (7 : ZMod 2147483647) ^ (1777718 + 1777718 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1777718 * (7 : ZMod 2147483647) ^ 1777718 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1777718] <;> rfl
  have h7110873 : (7 : ZMod 2147483647) ^ (7110873 : ℕ) = 21925355 := calc
    _ = (7 : ZMod 2147483647) ^ (3555436 + 3555436 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 3555436 * (7 : ZMod 2147483647) ^ 3555436 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3555436] <;> rfl
  have h14221746 : (7 : ZMod 2147483647) ^ (14221746 : ℕ) = 535044134 := calc
    _ = (7 : ZMod 2147483647) ^ (7110873 + 7110873 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 7110873 * (7 : ZMod 2147483647) ^ 7110873 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7110873] <;> rfl
  exact h14221746

private theorem mod_2147483647_6487866 : (7 : ZMod 2147483647) ^ (6487866 : ℕ) = 1761855083 := by
  have h1 : (7 : ZMod 2147483647) ^ (1 : ℕ) = 7 := rfl
  have h3 : (7 : ZMod 2147483647) ^ (3 : ℕ) = 343 := calc
    _ = (7 : ZMod 2147483647) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1 * (7 : ZMod 2147483647) ^ 1 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h6 : (7 : ZMod 2147483647) ^ (6 : ℕ) = 117649 := calc
    _ = (7 : ZMod 2147483647) ^ (3 + 3 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 3 * (7 : ZMod 2147483647) ^ 3 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h12 : (7 : ZMod 2147483647) ^ (12 : ℕ) = 956385319 := calc
    _ = (7 : ZMod 2147483647) ^ (6 + 6 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 6 * (7 : ZMod 2147483647) ^ 6 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h6] <;> rfl
  have h24 : (7 : ZMod 2147483647) ^ (24 : ℕ) = 470227511 := calc
    _ = (7 : ZMod 2147483647) ^ (12 + 12 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 12 * (7 : ZMod 2147483647) ^ 12 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h12] <;> rfl
  have h49 : (7 : ZMod 2147483647) ^ (49 : ℕ) = 2127448513 := calc
    _ = (7 : ZMod 2147483647) ^ (24 + 24 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 24 * (7 : ZMod 2147483647) ^ 24 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h24] <;> rfl
  have h98 : (7 : ZMod 2147483647) ^ (98 : ℕ) = 1098584363 := calc
    _ = (7 : ZMod 2147483647) ^ (49 + 49 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 49 * (7 : ZMod 2147483647) ^ 49 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h49] <;> rfl
  have h197 : (7 : ZMod 2147483647) ^ (197 : ℕ) = 1204377315 := calc
    _ = (7 : ZMod 2147483647) ^ (98 + 98 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 98 * (7 : ZMod 2147483647) ^ 98 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h98] <;> rfl
  have h395 : (7 : ZMod 2147483647) ^ (395 : ℕ) = 1635339425 := calc
    _ = (7 : ZMod 2147483647) ^ (197 + 197 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 197 * (7 : ZMod 2147483647) ^ 197 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h197] <;> rfl
  have h791 : (7 : ZMod 2147483647) ^ (791 : ℕ) = 1199962732 := calc
    _ = (7 : ZMod 2147483647) ^ (395 + 395 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 395 * (7 : ZMod 2147483647) ^ 395 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h395] <;> rfl
  have h1583 : (7 : ZMod 2147483647) ^ (1583 : ℕ) = 269226311 := calc
    _ = (7 : ZMod 2147483647) ^ (791 + 791 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 791 * (7 : ZMod 2147483647) ^ 791 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h791] <;> rfl
  have h3167 : (7 : ZMod 2147483647) ^ (3167 : ℕ) = 215396874 := calc
    _ = (7 : ZMod 2147483647) ^ (1583 + 1583 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1583 * (7 : ZMod 2147483647) ^ 1583 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1583] <;> rfl
  have h6335 : (7 : ZMod 2147483647) ^ (6335 : ℕ) = 415825199 := calc
    _ = (7 : ZMod 2147483647) ^ (3167 + 3167 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 3167 * (7 : ZMod 2147483647) ^ 3167 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3167] <;> rfl
  have h12671 : (7 : ZMod 2147483647) ^ (12671 : ℕ) = 1550958642 := calc
    _ = (7 : ZMod 2147483647) ^ (6335 + 6335 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 6335 * (7 : ZMod 2147483647) ^ 6335 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h6335] <;> rfl
  have h25343 : (7 : ZMod 2147483647) ^ (25343 : ℕ) = 174368244 := calc
    _ = (7 : ZMod 2147483647) ^ (12671 + 12671 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 12671 * (7 : ZMod 2147483647) ^ 12671 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h12671] <;> rfl
  have h50686 : (7 : ZMod 2147483647) ^ (50686 : ℕ) = 588020130 := calc
    _ = (7 : ZMod 2147483647) ^ (25343 + 25343 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 25343 * (7 : ZMod 2147483647) ^ 25343 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h25343] <;> rfl
  have h101372 : (7 : ZMod 2147483647) ^ (101372 : ℕ) = 1989369407 := calc
    _ = (7 : ZMod 2147483647) ^ (50686 + 50686 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 50686 * (7 : ZMod 2147483647) ^ 50686 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h50686] <;> rfl
  have h202745 : (7 : ZMod 2147483647) ^ (202745 : ℕ) = 641787029 := calc
    _ = (7 : ZMod 2147483647) ^ (101372 + 101372 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 101372 * (7 : ZMod 2147483647) ^ 101372 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h101372] <;> rfl
  have h405491 : (7 : ZMod 2147483647) ^ (405491 : ℕ) = 305845094 := calc
    _ = (7 : ZMod 2147483647) ^ (202745 + 202745 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 202745 * (7 : ZMod 2147483647) ^ 202745 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h202745] <;> rfl
  have h810983 : (7 : ZMod 2147483647) ^ (810983 : ℕ) = 1202562539 := calc
    _ = (7 : ZMod 2147483647) ^ (405491 + 405491 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 405491 * (7 : ZMod 2147483647) ^ 405491 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h405491] <;> rfl
  have h1621966 : (7 : ZMod 2147483647) ^ (1621966 : ℕ) = 759846237 := calc
    _ = (7 : ZMod 2147483647) ^ (810983 + 810983 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 810983 * (7 : ZMod 2147483647) ^ 810983 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h810983] <;> rfl
  have h3243933 : (7 : ZMod 2147483647) ^ (3243933 : ℕ) = 164185298 := calc
    _ = (7 : ZMod 2147483647) ^ (1621966 + 1621966 + 1 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 1621966 * (7 : ZMod 2147483647) ^ 1621966 * (7 : ZMod 2147483647) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1621966] <;> rfl
  have h6487866 : (7 : ZMod 2147483647) ^ (6487866 : ℕ) = 1761855083 := calc
    _ = (7 : ZMod 2147483647) ^ (3243933 + 3243933 : ℕ) := congrArg (fun e : ℕ => (7 : ZMod 2147483647) ^ e) (by rfl)
    _ = (7 : ZMod 2147483647) ^ 3243933 * (7 : ZMod 2147483647) ^ 3243933 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3243933] <;> rfl
  exact h6487866

private theorem prime2147483647 : Nat.Prime 2147483647 := by
  apply lucas_primality 2147483647 (7 : ZMod 2147483647)
  · exact mod_2147483647_2147483646
  · intro q hprime hdvd
    change q ∣ 2147483646 at hdvd
    rw [show (2147483646 : ℕ) = 2 * 3 * 3 * 7 * 11 * 31 * 151 * 331 by rfl] at hdvd
    simp only [hprime.dvd_mul, Nat.prime_dvd_prime_iff_eq hprime prime2, Nat.prime_dvd_prime_iff_eq hprime prime3, Nat.prime_dvd_prime_iff_eq hprime prime7, Nat.prime_dvd_prime_iff_eq hprime prime11, Nat.prime_dvd_prime_iff_eq hprime prime31, Nat.prime_dvd_prime_iff_eq hprime prime151, Nat.prime_dvd_prime_iff_eq hprime prime331] at hdvd
    rcases hdvd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · change (7 : ZMod 2147483647) ^ (1073741823 : ℕ) ≠ 1
      rw [mod_2147483647_1073741823]
      decide +kernel
    · change (7 : ZMod 2147483647) ^ (715827882 : ℕ) ≠ 1
      rw [mod_2147483647_715827882]
      decide +kernel
    · change (7 : ZMod 2147483647) ^ (715827882 : ℕ) ≠ 1
      rw [mod_2147483647_715827882]
      decide +kernel
    · change (7 : ZMod 2147483647) ^ (306783378 : ℕ) ≠ 1
      rw [mod_2147483647_306783378]
      decide +kernel
    · change (7 : ZMod 2147483647) ^ (195225786 : ℕ) ≠ 1
      rw [mod_2147483647_195225786]
      decide +kernel
    · change (7 : ZMod 2147483647) ^ (69273666 : ℕ) ≠ 1
      rw [mod_2147483647_69273666]
      decide +kernel
    · change (7 : ZMod 2147483647) ^ (14221746 : ℕ) ≠ 1
      rw [mod_2147483647_14221746]
      decide +kernel
    · change (7 : ZMod 2147483647) ^ (6487866 : ℕ) ≠ 1
      rw [mod_2147483647_6487866]
      decide +kernel

private theorem mPrime31 : Nat.Prime (2 ^ 31 - 1) := by
  change Nat.Prime 2147483647
  exact prime2147483647

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under nm/b41-nmc-triple-coincidence-count-le-31/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- New Mersenne Conjecture Triple-Coincidence Count #{3 ≤ p ≤ 31 Odd : Special Form ∧ M_p Prime ∧ W_p Prime} ≥ C (`|{3 <= p <= 31 odd : p in {2^k+-1, 4^k+-3} and Prime(2^p - 1) and Prime((2^p + 1)/3)}| >= C  (5 -> sharp 7)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 31).filter (fun p => p % 2 = 1 ∧ (∃ k ∈ Finset.Icc 1 6, p + 1 = 2 ^ k ∨ p = 2 ^ k + 1 ∨ p + 3 = 4 ^ k ∨ p = 4 ^ k + 3) ∧ Nat.Prime (2 ^ p - 1) ∧ Nat.Prime ((2 ^ p + 1) / 3))).card : ℕ) : ℝ)

theorem target_bound : target_pred (7) := by
  unfold target_pred
  have hsub : ({3, 5, 7, 13, 17, 19, 31} : Finset ℕ) ⊆ (Finset.Icc 3 31).filter (fun p => p % 2 = 1 ∧ (∃ k ∈ Finset.Icc 1 6, p + 1 = 2 ^ k ∨ p = 2 ^ k + 1 ∨ p + 3 = 4 ^ k ∨ p = 4 ^ k + 3) ∧ Nat.Prime (2 ^ p - 1) ∧ Nat.Prime ((2 ^ p + 1) / 3)) := by
    intro p hp
    fin_cases hp
    · exact Finset.mem_filter.mpr ⟨by decide, by decide,
        ⟨1, by decide, by decide⟩, mPrime3, wPrime3⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by decide,
        ⟨2, by decide, by decide⟩, mPrime5, wPrime5⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by decide,
        ⟨1, by decide, by decide⟩, mPrime7, wPrime7⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by decide,
        ⟨2, by decide, by decide⟩, mPrime13, wPrime13⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by decide,
        ⟨4, by decide, by decide⟩, mPrime17, wPrime17⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by decide,
        ⟨2, by decide, by decide⟩, mPrime19, wPrime19⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by decide,
        ⟨5, by decide, by decide⟩, mPrime31, wPrime31⟩
  have hcard : ({3, 5, 7, 13, 17, 19, 31} : Finset ℕ).card = 7 := by decide +kernel
  have h := Finset.card_le_card hsub
  rw [hcard] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
