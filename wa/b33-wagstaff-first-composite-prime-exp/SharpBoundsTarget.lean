import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 400000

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

private theorem prime3 : Nat.Prime 3 := by norm_num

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

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under wa/b33-wagstaff-first-composite-prime-exp/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest Prime Exponent p ≥ 5 for Which the Wagstaff Number (2^p + 1)/3 Is Composite (`min {p >= 5 prime : not Prime ((2^p + 1)/3)} = C = 29  (prime for p = 5, 7, 11, 13, 17, 19, 23)`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℝ) < C → Nat.Prime ((2 ^ p + 1) / 3)) ∧ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ (p : ℝ) ≤ C ∧ ¬ Nat.Prime ((2 ^ p + 1) / 3)

theorem target_bound : target_pred (29) := by
  refine ⟨?_, ⟨29, by norm_num, by norm_num, by norm_num, wPrime29⟩⟩
  intro p hprime hlo hhi
  have hlt : p < 29 := by exact_mod_cast hhi
  have hp : p ∈ Finset.Icc 5 28 := Finset.mem_Icc.mpr ⟨hlo, by omega⟩
  fin_cases hp <;> first | simp only [wPrime5, wPrime7, wPrime11, wPrime13, wPrime17, wPrime19, wPrime23, wPrime29] | norm_num at hprime

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
