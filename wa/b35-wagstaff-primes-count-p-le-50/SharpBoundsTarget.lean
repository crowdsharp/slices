import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.PowMod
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

private theorem wPrime37 : ¬ Nat.Prime ((2 ^ 37 + 1) / 3) := by
  change ¬ Nat.Prime 45812984491
  exact Nat.not_prime_of_dvd_of_lt (m := 1777) (by norm_num) (by norm_num) (by norm_num)

private theorem wPrime41 : ¬ Nat.Prime ((2 ^ 41 + 1) / 3) := by
  change ¬ Nat.Prime 733007751851
  exact Nat.not_prime_of_dvd_of_lt (m := 83) (by norm_num) (by norm_num) (by norm_num)

private theorem prime127 : Nat.Prime 127 := by norm_num

private theorem prime337 : Nat.Prime 337 := by norm_num

private theorem prime5419 : Nat.Prime 5419 := by norm_num

private theorem mod_2932031007403_2932031007402 : (3 : ZMod 2932031007403) ^ (2932031007402 : ℕ) = 1 := by
  have h1 : (3 : ZMod 2932031007403) ^ (1 : ℕ) = 3 := rfl
  have h2 : (3 : ZMod 2932031007403) ^ (2 : ℕ) = 9 := calc
    _ = (3 : ZMod 2932031007403) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1 * (3 : ZMod 2932031007403) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h5 : (3 : ZMod 2932031007403) ^ (5 : ℕ) = 243 := calc
    _ = (3 : ZMod 2932031007403) ^ (2 + 2 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2 * (3 : ZMod 2932031007403) ^ 2 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h10 : (3 : ZMod 2932031007403) ^ (10 : ℕ) = 59049 := calc
    _ = (3 : ZMod 2932031007403) ^ (5 + 5 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 5 * (3 : ZMod 2932031007403) ^ 5 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5] <;> rfl
  have h21 : (3 : ZMod 2932031007403) ^ (21 : ℕ) = 10460353203 := calc
    _ = (3 : ZMod 2932031007403) ^ (10 + 10 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 10 * (3 : ZMod 2932031007403) ^ 10 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10] <;> rfl
  have h42 : (3 : ZMod 2932031007403) ^ (42 : ℕ) = 1709867533321 := calc
    _ = (3 : ZMod 2932031007403) ^ (21 + 21 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 21 * (3 : ZMod 2932031007403) ^ 21 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21] <;> rfl
  have h85 : (3 : ZMod 2932031007403) ^ (85 : ℕ) = 2257192901101 := calc
    _ = (3 : ZMod 2932031007403) ^ (42 + 42 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 42 * (3 : ZMod 2932031007403) ^ 42 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h42] <;> rfl
  have h170 : (3 : ZMod 2932031007403) ^ (170 : ℕ) = 1014813098424 := calc
    _ = (3 : ZMod 2932031007403) ^ (85 + 85 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 85 * (3 : ZMod 2932031007403) ^ 85 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h85] <;> rfl
  have h341 : (3 : ZMod 2932031007403) ^ (341 : ℕ) = 2430936769063 := calc
    _ = (3 : ZMod 2932031007403) ^ (170 + 170 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 170 * (3 : ZMod 2932031007403) ^ 170 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h170] <;> rfl
  have h682 : (3 : ZMod 2932031007403) ^ (682 : ℕ) = 1014435416344 := calc
    _ = (3 : ZMod 2932031007403) ^ (341 + 341 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 341 * (3 : ZMod 2932031007403) ^ 341 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h341] <;> rfl
  have h1365 : (3 : ZMod 2932031007403) ^ (1365 : ℕ) = 2075577055689 := calc
    _ = (3 : ZMod 2932031007403) ^ (682 + 682 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 682 * (3 : ZMod 2932031007403) ^ 682 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h682] <;> rfl
  have h2730 : (3 : ZMod 2932031007403) ^ (2730 : ℕ) = 467204396201 := calc
    _ = (3 : ZMod 2932031007403) ^ (1365 + 1365 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1365 * (3 : ZMod 2932031007403) ^ 1365 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1365] <;> rfl
  have h5461 : (3 : ZMod 2932031007403) ^ (5461 : ℕ) = 2911973014023 := calc
    _ = (3 : ZMod 2932031007403) ^ (2730 + 2730 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2730 * (3 : ZMod 2932031007403) ^ 2730 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2730] <;> rfl
  have h10922 : (3 : ZMod 2932031007403) ^ (10922 : ℕ) = 1200127912034 := calc
    _ = (3 : ZMod 2932031007403) ^ (5461 + 5461 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 5461 * (3 : ZMod 2932031007403) ^ 5461 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5461] <;> rfl
  have h21845 : (3 : ZMod 2932031007403) ^ (21845 : ℕ) = 681212063961 := calc
    _ = (3 : ZMod 2932031007403) ^ (10922 + 10922 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 10922 * (3 : ZMod 2932031007403) ^ 10922 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10922] <;> rfl
  have h43690 : (3 : ZMod 2932031007403) ^ (43690 : ℕ) = 2812489097508 := calc
    _ = (3 : ZMod 2932031007403) ^ (21845 + 21845 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 21845 * (3 : ZMod 2932031007403) ^ 21845 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21845] <;> rfl
  have h87381 : (3 : ZMod 2932031007403) ^ (87381 : ℕ) = 1475868195961 := calc
    _ = (3 : ZMod 2932031007403) ^ (43690 + 43690 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 43690 * (3 : ZMod 2932031007403) ^ 43690 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h43690] <;> rfl
  have h174762 : (3 : ZMod 2932031007403) ^ (174762 : ℕ) = 1060630742286 := calc
    _ = (3 : ZMod 2932031007403) ^ (87381 + 87381 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 87381 * (3 : ZMod 2932031007403) ^ 87381 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h87381] <;> rfl
  have h349525 : (3 : ZMod 2932031007403) ^ (349525 : ℕ) = 676419391116 := calc
    _ = (3 : ZMod 2932031007403) ^ (174762 + 174762 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 174762 * (3 : ZMod 2932031007403) ^ 174762 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h174762] <;> rfl
  have h699050 : (3 : ZMod 2932031007403) ^ (699050 : ℕ) = 2155891918589 := calc
    _ = (3 : ZMod 2932031007403) ^ (349525 + 349525 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 349525 * (3 : ZMod 2932031007403) ^ 349525 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h349525] <;> rfl
  have h1398101 : (3 : ZMod 2932031007403) ^ (1398101 : ℕ) = 1658851191602 := calc
    _ = (3 : ZMod 2932031007403) ^ (699050 + 699050 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 699050 * (3 : ZMod 2932031007403) ^ 699050 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h699050] <;> rfl
  have h2796202 : (3 : ZMod 2932031007403) ^ (2796202 : ℕ) = 2382121195711 := calc
    _ = (3 : ZMod 2932031007403) ^ (1398101 + 1398101 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1398101 * (3 : ZMod 2932031007403) ^ 1398101 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1398101] <;> rfl
  have h5592405 : (3 : ZMod 2932031007403) ^ (5592405 : ℕ) = 1601394372874 := calc
    _ = (3 : ZMod 2932031007403) ^ (2796202 + 2796202 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2796202 * (3 : ZMod 2932031007403) ^ 2796202 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2796202] <;> rfl
  have h11184810 : (3 : ZMod 2932031007403) ^ (11184810 : ℕ) = 65457708555 := calc
    _ = (3 : ZMod 2932031007403) ^ (5592405 + 5592405 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 5592405 * (3 : ZMod 2932031007403) ^ 5592405 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5592405] <;> rfl
  have h22369621 : (3 : ZMod 2932031007403) ^ (22369621 : ℕ) = 1946508582615 := calc
    _ = (3 : ZMod 2932031007403) ^ (11184810 + 11184810 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 11184810 * (3 : ZMod 2932031007403) ^ 11184810 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h11184810] <;> rfl
  have h44739242 : (3 : ZMod 2932031007403) ^ (44739242 : ℕ) = 2218455466600 := calc
    _ = (3 : ZMod 2932031007403) ^ (22369621 + 22369621 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 22369621 * (3 : ZMod 2932031007403) ^ 22369621 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h22369621] <;> rfl
  have h89478485 : (3 : ZMod 2932031007403) ^ (89478485 : ℕ) = 2706193178401 := calc
    _ = (3 : ZMod 2932031007403) ^ (44739242 + 44739242 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 44739242 * (3 : ZMod 2932031007403) ^ 44739242 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h44739242] <;> rfl
  have h178956970 : (3 : ZMod 2932031007403) ^ (178956970 : ℕ) = 430808095712 := calc
    _ = (3 : ZMod 2932031007403) ^ (89478485 + 89478485 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 89478485 * (3 : ZMod 2932031007403) ^ 89478485 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h89478485] <;> rfl
  have h357913941 : (3 : ZMod 2932031007403) ^ (357913941 : ℕ) = 2310382452781 := calc
    _ = (3 : ZMod 2932031007403) ^ (178956970 + 178956970 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 178956970 * (3 : ZMod 2932031007403) ^ 178956970 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h178956970] <;> rfl
  have h715827882 : (3 : ZMod 2932031007403) ^ (715827882 : ℕ) = 1717111556157 := calc
    _ = (3 : ZMod 2932031007403) ^ (357913941 + 357913941 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 357913941 * (3 : ZMod 2932031007403) ^ 357913941 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h357913941] <;> rfl
  have h1431655765 : (3 : ZMod 2932031007403) ^ (1431655765 : ℕ) = 677893263639 := calc
    _ = (3 : ZMod 2932031007403) ^ (715827882 + 715827882 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 715827882 * (3 : ZMod 2932031007403) ^ 715827882 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h715827882] <;> rfl
  have h2863311530 : (3 : ZMod 2932031007403) ^ (2863311530 : ℕ) = 1499961621939 := calc
    _ = (3 : ZMod 2932031007403) ^ (1431655765 + 1431655765 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1431655765 * (3 : ZMod 2932031007403) ^ 1431655765 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1431655765] <;> rfl
  have h5726623061 : (3 : ZMod 2932031007403) ^ (5726623061 : ℕ) = 2555538107369 := calc
    _ = (3 : ZMod 2932031007403) ^ (2863311530 + 2863311530 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2863311530 * (3 : ZMod 2932031007403) ^ 2863311530 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2863311530] <;> rfl
  have h11453246122 : (3 : ZMod 2932031007403) ^ (11453246122 : ℕ) = 1082902502533 := calc
    _ = (3 : ZMod 2932031007403) ^ (5726623061 + 5726623061 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 5726623061 * (3 : ZMod 2932031007403) ^ 5726623061 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5726623061] <;> rfl
  have h22906492245 : (3 : ZMod 2932031007403) ^ (22906492245 : ℕ) = 1287470403201 := calc
    _ = (3 : ZMod 2932031007403) ^ (11453246122 + 11453246122 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 11453246122 * (3 : ZMod 2932031007403) ^ 11453246122 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h11453246122] <;> rfl
  have h45812984490 : (3 : ZMod 2932031007403) ^ (45812984490 : ℕ) = 1512431977942 := calc
    _ = (3 : ZMod 2932031007403) ^ (22906492245 + 22906492245 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 22906492245 * (3 : ZMod 2932031007403) ^ 22906492245 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h22906492245] <;> rfl
  have h91625968981 : (3 : ZMod 2932031007403) ^ (91625968981 : ℕ) = 1139497543708 := calc
    _ = (3 : ZMod 2932031007403) ^ (45812984490 + 45812984490 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 45812984490 * (3 : ZMod 2932031007403) ^ 45812984490 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h45812984490] <;> rfl
  have h183251937962 : (3 : ZMod 2932031007403) ^ (183251937962 : ℕ) = 321769766548 := calc
    _ = (3 : ZMod 2932031007403) ^ (91625968981 + 91625968981 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 91625968981 * (3 : ZMod 2932031007403) ^ 91625968981 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h91625968981] <;> rfl
  have h366503875925 : (3 : ZMod 2932031007403) ^ (366503875925 : ℕ) = 805311711815 := calc
    _ = (3 : ZMod 2932031007403) ^ (183251937962 + 183251937962 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 183251937962 * (3 : ZMod 2932031007403) ^ 183251937962 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h183251937962] <;> rfl
  have h733007751850 : (3 : ZMod 2932031007403) ^ (733007751850 : ℕ) = 2831653428263 := calc
    _ = (3 : ZMod 2932031007403) ^ (366503875925 + 366503875925 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 366503875925 * (3 : ZMod 2932031007403) ^ 366503875925 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h366503875925] <;> rfl
  have h1466015503701 : (3 : ZMod 2932031007403) ^ (1466015503701 : ℕ) = 2932031007402 := calc
    _ = (3 : ZMod 2932031007403) ^ (733007751850 + 733007751850 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 733007751850 * (3 : ZMod 2932031007403) ^ 733007751850 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h733007751850] <;> rfl
  have h2932031007402 : (3 : ZMod 2932031007403) ^ (2932031007402 : ℕ) = 1 := calc
    _ = (3 : ZMod 2932031007403) ^ (1466015503701 + 1466015503701 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1466015503701 * (3 : ZMod 2932031007403) ^ 1466015503701 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1466015503701] <;> rfl
  exact h2932031007402

private theorem mod_2932031007403_1466015503701 : (3 : ZMod 2932031007403) ^ (1466015503701 : ℕ) = 2932031007402 := by
  have h1 : (3 : ZMod 2932031007403) ^ (1 : ℕ) = 3 := rfl
  have h2 : (3 : ZMod 2932031007403) ^ (2 : ℕ) = 9 := calc
    _ = (3 : ZMod 2932031007403) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1 * (3 : ZMod 2932031007403) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h5 : (3 : ZMod 2932031007403) ^ (5 : ℕ) = 243 := calc
    _ = (3 : ZMod 2932031007403) ^ (2 + 2 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2 * (3 : ZMod 2932031007403) ^ 2 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h10 : (3 : ZMod 2932031007403) ^ (10 : ℕ) = 59049 := calc
    _ = (3 : ZMod 2932031007403) ^ (5 + 5 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 5 * (3 : ZMod 2932031007403) ^ 5 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5] <;> rfl
  have h21 : (3 : ZMod 2932031007403) ^ (21 : ℕ) = 10460353203 := calc
    _ = (3 : ZMod 2932031007403) ^ (10 + 10 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 10 * (3 : ZMod 2932031007403) ^ 10 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10] <;> rfl
  have h42 : (3 : ZMod 2932031007403) ^ (42 : ℕ) = 1709867533321 := calc
    _ = (3 : ZMod 2932031007403) ^ (21 + 21 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 21 * (3 : ZMod 2932031007403) ^ 21 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21] <;> rfl
  have h85 : (3 : ZMod 2932031007403) ^ (85 : ℕ) = 2257192901101 := calc
    _ = (3 : ZMod 2932031007403) ^ (42 + 42 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 42 * (3 : ZMod 2932031007403) ^ 42 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h42] <;> rfl
  have h170 : (3 : ZMod 2932031007403) ^ (170 : ℕ) = 1014813098424 := calc
    _ = (3 : ZMod 2932031007403) ^ (85 + 85 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 85 * (3 : ZMod 2932031007403) ^ 85 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h85] <;> rfl
  have h341 : (3 : ZMod 2932031007403) ^ (341 : ℕ) = 2430936769063 := calc
    _ = (3 : ZMod 2932031007403) ^ (170 + 170 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 170 * (3 : ZMod 2932031007403) ^ 170 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h170] <;> rfl
  have h682 : (3 : ZMod 2932031007403) ^ (682 : ℕ) = 1014435416344 := calc
    _ = (3 : ZMod 2932031007403) ^ (341 + 341 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 341 * (3 : ZMod 2932031007403) ^ 341 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h341] <;> rfl
  have h1365 : (3 : ZMod 2932031007403) ^ (1365 : ℕ) = 2075577055689 := calc
    _ = (3 : ZMod 2932031007403) ^ (682 + 682 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 682 * (3 : ZMod 2932031007403) ^ 682 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h682] <;> rfl
  have h2730 : (3 : ZMod 2932031007403) ^ (2730 : ℕ) = 467204396201 := calc
    _ = (3 : ZMod 2932031007403) ^ (1365 + 1365 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1365 * (3 : ZMod 2932031007403) ^ 1365 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1365] <;> rfl
  have h5461 : (3 : ZMod 2932031007403) ^ (5461 : ℕ) = 2911973014023 := calc
    _ = (3 : ZMod 2932031007403) ^ (2730 + 2730 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2730 * (3 : ZMod 2932031007403) ^ 2730 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2730] <;> rfl
  have h10922 : (3 : ZMod 2932031007403) ^ (10922 : ℕ) = 1200127912034 := calc
    _ = (3 : ZMod 2932031007403) ^ (5461 + 5461 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 5461 * (3 : ZMod 2932031007403) ^ 5461 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5461] <;> rfl
  have h21845 : (3 : ZMod 2932031007403) ^ (21845 : ℕ) = 681212063961 := calc
    _ = (3 : ZMod 2932031007403) ^ (10922 + 10922 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 10922 * (3 : ZMod 2932031007403) ^ 10922 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10922] <;> rfl
  have h43690 : (3 : ZMod 2932031007403) ^ (43690 : ℕ) = 2812489097508 := calc
    _ = (3 : ZMod 2932031007403) ^ (21845 + 21845 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 21845 * (3 : ZMod 2932031007403) ^ 21845 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21845] <;> rfl
  have h87381 : (3 : ZMod 2932031007403) ^ (87381 : ℕ) = 1475868195961 := calc
    _ = (3 : ZMod 2932031007403) ^ (43690 + 43690 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 43690 * (3 : ZMod 2932031007403) ^ 43690 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h43690] <;> rfl
  have h174762 : (3 : ZMod 2932031007403) ^ (174762 : ℕ) = 1060630742286 := calc
    _ = (3 : ZMod 2932031007403) ^ (87381 + 87381 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 87381 * (3 : ZMod 2932031007403) ^ 87381 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h87381] <;> rfl
  have h349525 : (3 : ZMod 2932031007403) ^ (349525 : ℕ) = 676419391116 := calc
    _ = (3 : ZMod 2932031007403) ^ (174762 + 174762 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 174762 * (3 : ZMod 2932031007403) ^ 174762 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h174762] <;> rfl
  have h699050 : (3 : ZMod 2932031007403) ^ (699050 : ℕ) = 2155891918589 := calc
    _ = (3 : ZMod 2932031007403) ^ (349525 + 349525 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 349525 * (3 : ZMod 2932031007403) ^ 349525 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h349525] <;> rfl
  have h1398101 : (3 : ZMod 2932031007403) ^ (1398101 : ℕ) = 1658851191602 := calc
    _ = (3 : ZMod 2932031007403) ^ (699050 + 699050 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 699050 * (3 : ZMod 2932031007403) ^ 699050 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h699050] <;> rfl
  have h2796202 : (3 : ZMod 2932031007403) ^ (2796202 : ℕ) = 2382121195711 := calc
    _ = (3 : ZMod 2932031007403) ^ (1398101 + 1398101 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1398101 * (3 : ZMod 2932031007403) ^ 1398101 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1398101] <;> rfl
  have h5592405 : (3 : ZMod 2932031007403) ^ (5592405 : ℕ) = 1601394372874 := calc
    _ = (3 : ZMod 2932031007403) ^ (2796202 + 2796202 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2796202 * (3 : ZMod 2932031007403) ^ 2796202 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2796202] <;> rfl
  have h11184810 : (3 : ZMod 2932031007403) ^ (11184810 : ℕ) = 65457708555 := calc
    _ = (3 : ZMod 2932031007403) ^ (5592405 + 5592405 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 5592405 * (3 : ZMod 2932031007403) ^ 5592405 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5592405] <;> rfl
  have h22369621 : (3 : ZMod 2932031007403) ^ (22369621 : ℕ) = 1946508582615 := calc
    _ = (3 : ZMod 2932031007403) ^ (11184810 + 11184810 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 11184810 * (3 : ZMod 2932031007403) ^ 11184810 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h11184810] <;> rfl
  have h44739242 : (3 : ZMod 2932031007403) ^ (44739242 : ℕ) = 2218455466600 := calc
    _ = (3 : ZMod 2932031007403) ^ (22369621 + 22369621 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 22369621 * (3 : ZMod 2932031007403) ^ 22369621 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h22369621] <;> rfl
  have h89478485 : (3 : ZMod 2932031007403) ^ (89478485 : ℕ) = 2706193178401 := calc
    _ = (3 : ZMod 2932031007403) ^ (44739242 + 44739242 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 44739242 * (3 : ZMod 2932031007403) ^ 44739242 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h44739242] <;> rfl
  have h178956970 : (3 : ZMod 2932031007403) ^ (178956970 : ℕ) = 430808095712 := calc
    _ = (3 : ZMod 2932031007403) ^ (89478485 + 89478485 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 89478485 * (3 : ZMod 2932031007403) ^ 89478485 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h89478485] <;> rfl
  have h357913941 : (3 : ZMod 2932031007403) ^ (357913941 : ℕ) = 2310382452781 := calc
    _ = (3 : ZMod 2932031007403) ^ (178956970 + 178956970 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 178956970 * (3 : ZMod 2932031007403) ^ 178956970 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h178956970] <;> rfl
  have h715827882 : (3 : ZMod 2932031007403) ^ (715827882 : ℕ) = 1717111556157 := calc
    _ = (3 : ZMod 2932031007403) ^ (357913941 + 357913941 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 357913941 * (3 : ZMod 2932031007403) ^ 357913941 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h357913941] <;> rfl
  have h1431655765 : (3 : ZMod 2932031007403) ^ (1431655765 : ℕ) = 677893263639 := calc
    _ = (3 : ZMod 2932031007403) ^ (715827882 + 715827882 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 715827882 * (3 : ZMod 2932031007403) ^ 715827882 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h715827882] <;> rfl
  have h2863311530 : (3 : ZMod 2932031007403) ^ (2863311530 : ℕ) = 1499961621939 := calc
    _ = (3 : ZMod 2932031007403) ^ (1431655765 + 1431655765 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1431655765 * (3 : ZMod 2932031007403) ^ 1431655765 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1431655765] <;> rfl
  have h5726623061 : (3 : ZMod 2932031007403) ^ (5726623061 : ℕ) = 2555538107369 := calc
    _ = (3 : ZMod 2932031007403) ^ (2863311530 + 2863311530 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2863311530 * (3 : ZMod 2932031007403) ^ 2863311530 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2863311530] <;> rfl
  have h11453246122 : (3 : ZMod 2932031007403) ^ (11453246122 : ℕ) = 1082902502533 := calc
    _ = (3 : ZMod 2932031007403) ^ (5726623061 + 5726623061 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 5726623061 * (3 : ZMod 2932031007403) ^ 5726623061 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5726623061] <;> rfl
  have h22906492245 : (3 : ZMod 2932031007403) ^ (22906492245 : ℕ) = 1287470403201 := calc
    _ = (3 : ZMod 2932031007403) ^ (11453246122 + 11453246122 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 11453246122 * (3 : ZMod 2932031007403) ^ 11453246122 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h11453246122] <;> rfl
  have h45812984490 : (3 : ZMod 2932031007403) ^ (45812984490 : ℕ) = 1512431977942 := calc
    _ = (3 : ZMod 2932031007403) ^ (22906492245 + 22906492245 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 22906492245 * (3 : ZMod 2932031007403) ^ 22906492245 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h22906492245] <;> rfl
  have h91625968981 : (3 : ZMod 2932031007403) ^ (91625968981 : ℕ) = 1139497543708 := calc
    _ = (3 : ZMod 2932031007403) ^ (45812984490 + 45812984490 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 45812984490 * (3 : ZMod 2932031007403) ^ 45812984490 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h45812984490] <;> rfl
  have h183251937962 : (3 : ZMod 2932031007403) ^ (183251937962 : ℕ) = 321769766548 := calc
    _ = (3 : ZMod 2932031007403) ^ (91625968981 + 91625968981 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 91625968981 * (3 : ZMod 2932031007403) ^ 91625968981 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h91625968981] <;> rfl
  have h366503875925 : (3 : ZMod 2932031007403) ^ (366503875925 : ℕ) = 805311711815 := calc
    _ = (3 : ZMod 2932031007403) ^ (183251937962 + 183251937962 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 183251937962 * (3 : ZMod 2932031007403) ^ 183251937962 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h183251937962] <;> rfl
  have h733007751850 : (3 : ZMod 2932031007403) ^ (733007751850 : ℕ) = 2831653428263 := calc
    _ = (3 : ZMod 2932031007403) ^ (366503875925 + 366503875925 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 366503875925 * (3 : ZMod 2932031007403) ^ 366503875925 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h366503875925] <;> rfl
  have h1466015503701 : (3 : ZMod 2932031007403) ^ (1466015503701 : ℕ) = 2932031007402 := calc
    _ = (3 : ZMod 2932031007403) ^ (733007751850 + 733007751850 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 733007751850 * (3 : ZMod 2932031007403) ^ 733007751850 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h733007751850] <;> rfl
  exact h1466015503701

private theorem mod_2932031007403_977343669134 : (3 : ZMod 2932031007403) ^ (977343669134 : ℕ) = 1616581872411 := by
  have h1 : (3 : ZMod 2932031007403) ^ (1 : ℕ) = 3 := rfl
  have h3 : (3 : ZMod 2932031007403) ^ (3 : ℕ) = 27 := calc
    _ = (3 : ZMod 2932031007403) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1 * (3 : ZMod 2932031007403) ^ 1 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h7 : (3 : ZMod 2932031007403) ^ (7 : ℕ) = 2187 := calc
    _ = (3 : ZMod 2932031007403) ^ (3 + 3 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 3 * (3 : ZMod 2932031007403) ^ 3 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h14 : (3 : ZMod 2932031007403) ^ (14 : ℕ) = 4782969 := calc
    _ = (3 : ZMod 2932031007403) ^ (7 + 7 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 7 * (3 : ZMod 2932031007403) ^ 7 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7] <;> rfl
  have h28 : (3 : ZMod 2932031007403) ^ (28 : ℕ) = 2352575403140 := calc
    _ = (3 : ZMod 2932031007403) ^ (14 + 14 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 14 * (3 : ZMod 2932031007403) ^ 14 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h14] <;> rfl
  have h56 : (3 : ZMod 2932031007403) ^ (56 : ℕ) = 2617806807224 := calc
    _ = (3 : ZMod 2932031007403) ^ (28 + 28 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 28 * (3 : ZMod 2932031007403) ^ 28 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h28] <;> rfl
  have h113 : (3 : ZMod 2932031007403) ^ (113 : ℕ) = 271695855166 := calc
    _ = (3 : ZMod 2932031007403) ^ (56 + 56 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 56 * (3 : ZMod 2932031007403) ^ 56 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h56] <;> rfl
  have h227 : (3 : ZMod 2932031007403) ^ (227 : ℕ) = 2887789455931 := calc
    _ = (3 : ZMod 2932031007403) ^ (113 + 113 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 113 * (3 : ZMod 2932031007403) ^ 113 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h113] <;> rfl
  have h455 : (3 : ZMod 2932031007403) ^ (455 : ℕ) = 2245085519808 := calc
    _ = (3 : ZMod 2932031007403) ^ (227 + 227 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 227 * (3 : ZMod 2932031007403) ^ 227 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h227] <;> rfl
  have h910 : (3 : ZMod 2932031007403) ^ (910 : ℕ) = 2272580267116 := calc
    _ = (3 : ZMod 2932031007403) ^ (455 + 455 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 455 * (3 : ZMod 2932031007403) ^ 455 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h455] <;> rfl
  have h1820 : (3 : ZMod 2932031007403) ^ (1820 : ℕ) = 1205421772253 := calc
    _ = (3 : ZMod 2932031007403) ^ (910 + 910 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 910 * (3 : ZMod 2932031007403) ^ 910 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h910] <;> rfl
  have h3640 : (3 : ZMod 2932031007403) ^ (3640 : ℕ) = 396294863614 := calc
    _ = (3 : ZMod 2932031007403) ^ (1820 + 1820 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1820 * (3 : ZMod 2932031007403) ^ 1820 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1820] <;> rfl
  have h7281 : (3 : ZMod 2932031007403) ^ (7281 : ℕ) = 1689538172378 := calc
    _ = (3 : ZMod 2932031007403) ^ (3640 + 3640 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 3640 * (3 : ZMod 2932031007403) ^ 3640 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3640] <;> rfl
  have h14563 : (3 : ZMod 2932031007403) ^ (14563 : ℕ) = 942803285578 := calc
    _ = (3 : ZMod 2932031007403) ^ (7281 + 7281 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 7281 * (3 : ZMod 2932031007403) ^ 7281 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7281] <;> rfl
  have h29127 : (3 : ZMod 2932031007403) ^ (29127 : ℕ) = 1850515922721 := calc
    _ = (3 : ZMod 2932031007403) ^ (14563 + 14563 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 14563 * (3 : ZMod 2932031007403) ^ 14563 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h14563] <;> rfl
  have h58254 : (3 : ZMod 2932031007403) ^ (58254 : ℕ) = 841384766941 := calc
    _ = (3 : ZMod 2932031007403) ^ (29127 + 29127 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 29127 * (3 : ZMod 2932031007403) ^ 29127 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h29127] <;> rfl
  have h116508 : (3 : ZMod 2932031007403) ^ (116508 : ℕ) = 674147896792 := calc
    _ = (3 : ZMod 2932031007403) ^ (58254 + 58254 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 58254 * (3 : ZMod 2932031007403) ^ 58254 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h58254] <;> rfl
  have h233016 : (3 : ZMod 2932031007403) ^ (233016 : ℕ) = 1217994240389 := calc
    _ = (3 : ZMod 2932031007403) ^ (116508 + 116508 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 116508 * (3 : ZMod 2932031007403) ^ 116508 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h116508] <;> rfl
  have h466033 : (3 : ZMod 2932031007403) ^ (466033 : ℕ) = 2693847744850 := calc
    _ = (3 : ZMod 2932031007403) ^ (233016 + 233016 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 233016 * (3 : ZMod 2932031007403) ^ 233016 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h233016] <;> rfl
  have h932067 : (3 : ZMod 2932031007403) ^ (932067 : ℕ) = 2140274625059 := calc
    _ = (3 : ZMod 2932031007403) ^ (466033 + 466033 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 466033 * (3 : ZMod 2932031007403) ^ 466033 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h466033] <;> rfl
  have h1864135 : (3 : ZMod 2932031007403) ^ (1864135 : ℕ) = 2697022189366 := calc
    _ = (3 : ZMod 2932031007403) ^ (932067 + 932067 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 932067 * (3 : ZMod 2932031007403) ^ 932067 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h932067] <;> rfl
  have h3728270 : (3 : ZMod 2932031007403) ^ (3728270 : ℕ) = 1853439258020 := calc
    _ = (3 : ZMod 2932031007403) ^ (1864135 + 1864135 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1864135 * (3 : ZMod 2932031007403) ^ 1864135 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1864135] <;> rfl
  have h7456540 : (3 : ZMod 2932031007403) ^ (7456540 : ℕ) = 1906449185916 := calc
    _ = (3 : ZMod 2932031007403) ^ (3728270 + 3728270 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 3728270 * (3 : ZMod 2932031007403) ^ 3728270 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3728270] <;> rfl
  have h14913080 : (3 : ZMod 2932031007403) ^ (14913080 : ℕ) = 2640704334817 := calc
    _ = (3 : ZMod 2932031007403) ^ (7456540 + 7456540 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 7456540 * (3 : ZMod 2932031007403) ^ 7456540 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7456540] <;> rfl
  have h29826161 : (3 : ZMod 2932031007403) ^ (29826161 : ℕ) = 2714690850189 := calc
    _ = (3 : ZMod 2932031007403) ^ (14913080 + 14913080 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 14913080 * (3 : ZMod 2932031007403) ^ 14913080 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h14913080] <;> rfl
  have h59652323 : (3 : ZMod 2932031007403) ^ (59652323 : ℕ) = 2898815005442 := calc
    _ = (3 : ZMod 2932031007403) ^ (29826161 + 29826161 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 29826161 * (3 : ZMod 2932031007403) ^ 29826161 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h29826161] <;> rfl
  have h119304647 : (3 : ZMod 2932031007403) ^ (119304647 : ℕ) = 1136042981234 := calc
    _ = (3 : ZMod 2932031007403) ^ (59652323 + 59652323 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 59652323 * (3 : ZMod 2932031007403) ^ 59652323 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h59652323] <;> rfl
  have h238609294 : (3 : ZMod 2932031007403) ^ (238609294 : ℕ) = 1531687495557 := calc
    _ = (3 : ZMod 2932031007403) ^ (119304647 + 119304647 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 119304647 * (3 : ZMod 2932031007403) ^ 119304647 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h119304647] <;> rfl
  have h477218588 : (3 : ZMod 2932031007403) ^ (477218588 : ℕ) = 1258198980830 := calc
    _ = (3 : ZMod 2932031007403) ^ (238609294 + 238609294 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 238609294 * (3 : ZMod 2932031007403) ^ 238609294 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h238609294] <;> rfl
  have h954437176 : (3 : ZMod 2932031007403) ^ (954437176 : ℕ) = 2717569859847 := calc
    _ = (3 : ZMod 2932031007403) ^ (477218588 + 477218588 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 477218588 * (3 : ZMod 2932031007403) ^ 477218588 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h477218588] <;> rfl
  have h1908874353 : (3 : ZMod 2932031007403) ^ (1908874353 : ℕ) = 1883029375738 := calc
    _ = (3 : ZMod 2932031007403) ^ (954437176 + 954437176 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 954437176 * (3 : ZMod 2932031007403) ^ 954437176 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h954437176] <;> rfl
  have h3817748707 : (3 : ZMod 2932031007403) ^ (3817748707 : ℕ) = 2688619984379 := calc
    _ = (3 : ZMod 2932031007403) ^ (1908874353 + 1908874353 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1908874353 * (3 : ZMod 2932031007403) ^ 1908874353 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1908874353] <;> rfl
  have h7635497415 : (3 : ZMod 2932031007403) ^ (7635497415 : ℕ) = 1952141961378 := calc
    _ = (3 : ZMod 2932031007403) ^ (3817748707 + 3817748707 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 3817748707 * (3 : ZMod 2932031007403) ^ 3817748707 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3817748707] <;> rfl
  have h15270994830 : (3 : ZMod 2932031007403) ^ (15270994830 : ℕ) = 2020359194376 := calc
    _ = (3 : ZMod 2932031007403) ^ (7635497415 + 7635497415 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 7635497415 * (3 : ZMod 2932031007403) ^ 7635497415 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7635497415] <;> rfl
  have h30541989660 : (3 : ZMod 2932031007403) ^ (30541989660 : ℕ) = 193402123551 := calc
    _ = (3 : ZMod 2932031007403) ^ (15270994830 + 15270994830 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 15270994830 * (3 : ZMod 2932031007403) ^ 15270994830 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h15270994830] <;> rfl
  have h61083979320 : (3 : ZMod 2932031007403) ^ (61083979320 : ℕ) = 2528159788265 := calc
    _ = (3 : ZMod 2932031007403) ^ (30541989660 + 30541989660 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 30541989660 * (3 : ZMod 2932031007403) ^ 30541989660 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h30541989660] <;> rfl
  have h122167958641 : (3 : ZMod 2932031007403) ^ (122167958641 : ℕ) = 2848409537848 := calc
    _ = (3 : ZMod 2932031007403) ^ (61083979320 + 61083979320 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 61083979320 * (3 : ZMod 2932031007403) ^ 61083979320 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h61083979320] <;> rfl
  have h244335917283 : (3 : ZMod 2932031007403) ^ (244335917283 : ℕ) = 1415826714131 := calc
    _ = (3 : ZMod 2932031007403) ^ (122167958641 + 122167958641 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 122167958641 * (3 : ZMod 2932031007403) ^ 122167958641 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h122167958641] <;> rfl
  have h488671834567 : (3 : ZMod 2932031007403) ^ (488671834567 : ℕ) = 1616581872412 := calc
    _ = (3 : ZMod 2932031007403) ^ (244335917283 + 244335917283 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 244335917283 * (3 : ZMod 2932031007403) ^ 244335917283 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h244335917283] <;> rfl
  have h977343669134 : (3 : ZMod 2932031007403) ^ (977343669134 : ℕ) = 1616581872411 := calc
    _ = (3 : ZMod 2932031007403) ^ (488671834567 + 488671834567 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 488671834567 * (3 : ZMod 2932031007403) ^ 488671834567 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h488671834567] <;> rfl
  exact h977343669134

private theorem mod_2932031007403_418861572486 : (3 : ZMod 2932031007403) ^ (418861572486 : ℕ) = 622869028911 := by
  have h1 : (3 : ZMod 2932031007403) ^ (1 : ℕ) = 3 := rfl
  have h3 : (3 : ZMod 2932031007403) ^ (3 : ℕ) = 27 := calc
    _ = (3 : ZMod 2932031007403) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1 * (3 : ZMod 2932031007403) ^ 1 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h6 : (3 : ZMod 2932031007403) ^ (6 : ℕ) = 729 := calc
    _ = (3 : ZMod 2932031007403) ^ (3 + 3 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 3 * (3 : ZMod 2932031007403) ^ 3 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h12 : (3 : ZMod 2932031007403) ^ (12 : ℕ) = 531441 := calc
    _ = (3 : ZMod 2932031007403) ^ (6 + 6 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 6 * (3 : ZMod 2932031007403) ^ 6 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h6] <;> rfl
  have h24 : (3 : ZMod 2932031007403) ^ (24 : ℕ) = 282429536481 := calc
    _ = (3 : ZMod 2932031007403) ^ (12 + 12 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 12 * (3 : ZMod 2932031007403) ^ 12 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h12] <;> rfl
  have h48 : (3 : ZMod 2932031007403) ^ (48 : ℕ) = 380253644734 := calc
    _ = (3 : ZMod 2932031007403) ^ (24 + 24 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 24 * (3 : ZMod 2932031007403) ^ 24 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h24] <;> rfl
  have h97 : (3 : ZMod 2932031007403) ^ (97 : ℕ) = 598681271569 := calc
    _ = (3 : ZMod 2932031007403) ^ (48 + 48 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 48 * (3 : ZMod 2932031007403) ^ 48 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h48] <;> rfl
  have h195 : (3 : ZMod 2932031007403) ^ (195 : ℕ) = 2799550226667 := calc
    _ = (3 : ZMod 2932031007403) ^ (97 + 97 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 97 * (3 : ZMod 2932031007403) ^ 97 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h97] <;> rfl
  have h390 : (3 : ZMod 2932031007403) ^ (390 : ℕ) = 701908079387 := calc
    _ = (3 : ZMod 2932031007403) ^ (195 + 195 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 195 * (3 : ZMod 2932031007403) ^ 195 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h195] <;> rfl
  have h780 : (3 : ZMod 2932031007403) ^ (780 : ℕ) = 1304855164606 := calc
    _ = (3 : ZMod 2932031007403) ^ (390 + 390 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 390 * (3 : ZMod 2932031007403) ^ 390 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h390] <;> rfl
  have h1560 : (3 : ZMod 2932031007403) ^ (1560 : ℕ) = 2350733917150 := calc
    _ = (3 : ZMod 2932031007403) ^ (780 + 780 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 780 * (3 : ZMod 2932031007403) ^ 780 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h780] <;> rfl
  have h3120 : (3 : ZMod 2932031007403) ^ (3120 : ℕ) = 1864696112270 := calc
    _ = (3 : ZMod 2932031007403) ^ (1560 + 1560 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1560 * (3 : ZMod 2932031007403) ^ 1560 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1560] <;> rfl
  have h6241 : (3 : ZMod 2932031007403) ^ (6241 : ℕ) = 72424893220 := calc
    _ = (3 : ZMod 2932031007403) ^ (3120 + 3120 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 3120 * (3 : ZMod 2932031007403) ^ 3120 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3120] <;> rfl
  have h12483 : (3 : ZMod 2932031007403) ^ (12483 : ℕ) = 1464888125009 := calc
    _ = (3 : ZMod 2932031007403) ^ (6241 + 6241 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 6241 * (3 : ZMod 2932031007403) ^ 6241 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h6241] <;> rfl
  have h24966 : (3 : ZMod 2932031007403) ^ (24966 : ℕ) = 784159694161 := calc
    _ = (3 : ZMod 2932031007403) ^ (12483 + 12483 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 12483 * (3 : ZMod 2932031007403) ^ 12483 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h12483] <;> rfl
  have h49932 : (3 : ZMod 2932031007403) ^ (49932 : ℕ) = 2085056850978 := calc
    _ = (3 : ZMod 2932031007403) ^ (24966 + 24966 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 24966 * (3 : ZMod 2932031007403) ^ 24966 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h24966] <;> rfl
  have h99864 : (3 : ZMod 2932031007403) ^ (99864 : ℕ) = 480426318556 := calc
    _ = (3 : ZMod 2932031007403) ^ (49932 + 49932 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 49932 * (3 : ZMod 2932031007403) ^ 49932 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h49932] <;> rfl
  have h199728 : (3 : ZMod 2932031007403) ^ (199728 : ℕ) = 1563646112052 := calc
    _ = (3 : ZMod 2932031007403) ^ (99864 + 99864 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 99864 * (3 : ZMod 2932031007403) ^ 99864 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h99864] <;> rfl
  have h399457 : (3 : ZMod 2932031007403) ^ (399457 : ℕ) = 2682161804521 := calc
    _ = (3 : ZMod 2932031007403) ^ (199728 + 199728 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 199728 * (3 : ZMod 2932031007403) ^ 199728 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h199728] <;> rfl
  have h798915 : (3 : ZMod 2932031007403) ^ (798915 : ℕ) = 1749317952800 := calc
    _ = (3 : ZMod 2932031007403) ^ (399457 + 399457 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 399457 * (3 : ZMod 2932031007403) ^ 399457 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h399457] <;> rfl
  have h1597830 : (3 : ZMod 2932031007403) ^ (1597830 : ℕ) = 1454248376292 := calc
    _ = (3 : ZMod 2932031007403) ^ (798915 + 798915 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 798915 * (3 : ZMod 2932031007403) ^ 798915 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h798915] <;> rfl
  have h3195660 : (3 : ZMod 2932031007403) ^ (3195660 : ℕ) = 734504946615 := calc
    _ = (3 : ZMod 2932031007403) ^ (1597830 + 1597830 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1597830 * (3 : ZMod 2932031007403) ^ 1597830 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1597830] <;> rfl
  have h6391320 : (3 : ZMod 2932031007403) ^ (6391320 : ℕ) = 1130624072436 := calc
    _ = (3 : ZMod 2932031007403) ^ (3195660 + 3195660 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 3195660 * (3 : ZMod 2932031007403) ^ 3195660 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3195660] <;> rfl
  have h12782640 : (3 : ZMod 2932031007403) ^ (12782640 : ℕ) = 811358206587 := calc
    _ = (3 : ZMod 2932031007403) ^ (6391320 + 6391320 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 6391320 * (3 : ZMod 2932031007403) ^ 6391320 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h6391320] <;> rfl
  have h25565281 : (3 : ZMod 2932031007403) ^ (25565281 : ℕ) = 2197400127790 := calc
    _ = (3 : ZMod 2932031007403) ^ (12782640 + 12782640 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 12782640 * (3 : ZMod 2932031007403) ^ 12782640 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h12782640] <;> rfl
  have h51130563 : (3 : ZMod 2932031007403) ^ (51130563 : ℕ) = 2784471998066 := calc
    _ = (3 : ZMod 2932031007403) ^ (25565281 + 25565281 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 25565281 * (3 : ZMod 2932031007403) ^ 25565281 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h25565281] <;> rfl
  have h102261126 : (3 : ZMod 2932031007403) ^ (102261126 : ℕ) = 2354873823747 := calc
    _ = (3 : ZMod 2932031007403) ^ (51130563 + 51130563 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 51130563 * (3 : ZMod 2932031007403) ^ 51130563 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h51130563] <;> rfl
  have h204522252 : (3 : ZMod 2932031007403) ^ (204522252 : ℕ) = 1799165802859 := calc
    _ = (3 : ZMod 2932031007403) ^ (102261126 + 102261126 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 102261126 * (3 : ZMod 2932031007403) ^ 102261126 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h102261126] <;> rfl
  have h409044504 : (3 : ZMod 2932031007403) ^ (409044504 : ℕ) = 2547314280719 := calc
    _ = (3 : ZMod 2932031007403) ^ (204522252 + 204522252 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 204522252 * (3 : ZMod 2932031007403) ^ 204522252 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h204522252] <;> rfl
  have h818089008 : (3 : ZMod 2932031007403) ^ (818089008 : ℕ) = 277682177682 := calc
    _ = (3 : ZMod 2932031007403) ^ (409044504 + 409044504 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 409044504 * (3 : ZMod 2932031007403) ^ 409044504 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h409044504] <;> rfl
  have h1636178017 : (3 : ZMod 2932031007403) ^ (1636178017 : ℕ) = 1739459209822 := calc
    _ = (3 : ZMod 2932031007403) ^ (818089008 + 818089008 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 818089008 * (3 : ZMod 2932031007403) ^ 818089008 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h818089008] <;> rfl
  have h3272356035 : (3 : ZMod 2932031007403) ^ (3272356035 : ℕ) = 1099879351173 := calc
    _ = (3 : ZMod 2932031007403) ^ (1636178017 + 1636178017 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1636178017 * (3 : ZMod 2932031007403) ^ 1636178017 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1636178017] <;> rfl
  have h6544712070 : (3 : ZMod 2932031007403) ^ (6544712070 : ℕ) = 220163171883 := calc
    _ = (3 : ZMod 2932031007403) ^ (3272356035 + 3272356035 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 3272356035 * (3 : ZMod 2932031007403) ^ 3272356035 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3272356035] <;> rfl
  have h13089424140 : (3 : ZMod 2932031007403) ^ (13089424140 : ℕ) = 2464603466576 := calc
    _ = (3 : ZMod 2932031007403) ^ (6544712070 + 6544712070 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 6544712070 * (3 : ZMod 2932031007403) ^ 6544712070 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h6544712070] <;> rfl
  have h26178848280 : (3 : ZMod 2932031007403) ^ (26178848280 : ℕ) = 2661014008079 := calc
    _ = (3 : ZMod 2932031007403) ^ (13089424140 + 13089424140 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 13089424140 * (3 : ZMod 2932031007403) ^ 13089424140 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h13089424140] <;> rfl
  have h52357696560 : (3 : ZMod 2932031007403) ^ (52357696560 : ℕ) = 1471490929220 := calc
    _ = (3 : ZMod 2932031007403) ^ (26178848280 + 26178848280 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 26178848280 * (3 : ZMod 2932031007403) ^ 26178848280 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h26178848280] <;> rfl
  have h104715393121 : (3 : ZMod 2932031007403) ^ (104715393121 : ℕ) = 1496363183657 := calc
    _ = (3 : ZMod 2932031007403) ^ (52357696560 + 52357696560 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 52357696560 * (3 : ZMod 2932031007403) ^ 52357696560 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h52357696560] <;> rfl
  have h209430786243 : (3 : ZMod 2932031007403) ^ (209430786243 : ℕ) = 1728300962337 := calc
    _ = (3 : ZMod 2932031007403) ^ (104715393121 + 104715393121 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 104715393121 * (3 : ZMod 2932031007403) ^ 104715393121 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h104715393121] <;> rfl
  have h418861572486 : (3 : ZMod 2932031007403) ^ (418861572486 : ℕ) = 622869028911 := calc
    _ = (3 : ZMod 2932031007403) ^ (209430786243 + 209430786243 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 209430786243 * (3 : ZMod 2932031007403) ^ 209430786243 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h209430786243] <;> rfl
  exact h418861572486

private theorem mod_2932031007403_68186767614 : (3 : ZMod 2932031007403) ^ (68186767614 : ℕ) = 2931494136491 := by
  have h1 : (3 : ZMod 2932031007403) ^ (1 : ℕ) = 3 := rfl
  have h3 : (3 : ZMod 2932031007403) ^ (3 : ℕ) = 27 := calc
    _ = (3 : ZMod 2932031007403) ^ (1 + 1 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1 * (3 : ZMod 2932031007403) ^ 1 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h7 : (3 : ZMod 2932031007403) ^ (7 : ℕ) = 2187 := calc
    _ = (3 : ZMod 2932031007403) ^ (3 + 3 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 3 * (3 : ZMod 2932031007403) ^ 3 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h3] <;> rfl
  have h15 : (3 : ZMod 2932031007403) ^ (15 : ℕ) = 14348907 := calc
    _ = (3 : ZMod 2932031007403) ^ (7 + 7 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 7 * (3 : ZMod 2932031007403) ^ 7 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h7] <;> rfl
  have h31 : (3 : ZMod 2932031007403) ^ (31 : ℕ) = 1946884729317 := calc
    _ = (3 : ZMod 2932031007403) ^ (15 + 15 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 15 * (3 : ZMod 2932031007403) ^ 15 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h15] <;> rfl
  have h63 : (3 : ZMod 2932031007403) ^ (63 : ℕ) = 1818960948232 := calc
    _ = (3 : ZMod 2932031007403) ^ (31 + 31 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 31 * (3 : ZMod 2932031007403) ^ 31 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h31] <;> rfl
  have h127 : (3 : ZMod 2932031007403) ^ (127 : ℕ) = 1525834369418 := calc
    _ = (3 : ZMod 2932031007403) ^ (63 + 63 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 63 * (3 : ZMod 2932031007403) ^ 63 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h63] <;> rfl
  have h254 : (3 : ZMod 2932031007403) ^ (254 : ℕ) = 1496012331302 := calc
    _ = (3 : ZMod 2932031007403) ^ (127 + 127 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 127 * (3 : ZMod 2932031007403) ^ 127 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h127] <;> rfl
  have h508 : (3 : ZMod 2932031007403) ^ (508 : ℕ) = 2107297030413 := calc
    _ = (3 : ZMod 2932031007403) ^ (254 + 254 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 254 * (3 : ZMod 2932031007403) ^ 254 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h254] <;> rfl
  have h1016 : (3 : ZMod 2932031007403) ^ (1016 : ℕ) = 2783122465600 := calc
    _ = (3 : ZMod 2932031007403) ^ (508 + 508 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 508 * (3 : ZMod 2932031007403) ^ 508 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h508] <;> rfl
  have h2032 : (3 : ZMod 2932031007403) ^ (2032 : ℕ) = 838363973438 := calc
    _ = (3 : ZMod 2932031007403) ^ (1016 + 1016 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1016 * (3 : ZMod 2932031007403) ^ 1016 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1016] <;> rfl
  have h4064 : (3 : ZMod 2932031007403) ^ (4064 : ℕ) = 201361818803 := calc
    _ = (3 : ZMod 2932031007403) ^ (2032 + 2032 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2032 * (3 : ZMod 2932031007403) ^ 2032 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2032] <;> rfl
  have h8128 : (3 : ZMod 2932031007403) ^ (8128 : ℕ) = 1280587987345 := calc
    _ = (3 : ZMod 2932031007403) ^ (4064 + 4064 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 4064 * (3 : ZMod 2932031007403) ^ 4064 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4064] <;> rfl
  have h16256 : (3 : ZMod 2932031007403) ^ (16256 : ℕ) = 2232546317216 := calc
    _ = (3 : ZMod 2932031007403) ^ (8128 + 8128 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 8128 * (3 : ZMod 2932031007403) ^ 8128 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8128] <;> rfl
  have h32513 : (3 : ZMod 2932031007403) ^ (32513 : ℕ) = 884914149200 := calc
    _ = (3 : ZMod 2932031007403) ^ (16256 + 16256 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 16256 * (3 : ZMod 2932031007403) ^ 16256 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h16256] <;> rfl
  have h65027 : (3 : ZMod 2932031007403) ^ (65027 : ℕ) = 1968302858831 := calc
    _ = (3 : ZMod 2932031007403) ^ (32513 + 32513 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 32513 * (3 : ZMod 2932031007403) ^ 32513 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h32513] <;> rfl
  have h130055 : (3 : ZMod 2932031007403) ^ (130055 : ℕ) = 825102837375 := calc
    _ = (3 : ZMod 2932031007403) ^ (65027 + 65027 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 65027 * (3 : ZMod 2932031007403) ^ 65027 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h65027] <;> rfl
  have h260111 : (3 : ZMod 2932031007403) ^ (260111 : ℕ) = 390817442005 := calc
    _ = (3 : ZMod 2932031007403) ^ (130055 + 130055 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 130055 * (3 : ZMod 2932031007403) ^ 130055 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h130055] <;> rfl
  have h520223 : (3 : ZMod 2932031007403) ^ (520223 : ℕ) = 1817574829429 := calc
    _ = (3 : ZMod 2932031007403) ^ (260111 + 260111 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 260111 * (3 : ZMod 2932031007403) ^ 260111 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h260111] <;> rfl
  have h1040447 : (3 : ZMod 2932031007403) ^ (1040447 : ℕ) = 835388871041 := calc
    _ = (3 : ZMod 2932031007403) ^ (520223 + 520223 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 520223 * (3 : ZMod 2932031007403) ^ 520223 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h520223] <;> rfl
  have h2080895 : (3 : ZMod 2932031007403) ^ (2080895 : ℕ) = 2279131402436 := calc
    _ = (3 : ZMod 2932031007403) ^ (1040447 + 1040447 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1040447 * (3 : ZMod 2932031007403) ^ 1040447 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1040447] <;> rfl
  have h4161790 : (3 : ZMod 2932031007403) ^ (4161790 : ℕ) = 270582120084 := calc
    _ = (3 : ZMod 2932031007403) ^ (2080895 + 2080895 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2080895 * (3 : ZMod 2932031007403) ^ 2080895 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2080895] <;> rfl
  have h8323580 : (3 : ZMod 2932031007403) ^ (8323580 : ℕ) = 125059036465 := calc
    _ = (3 : ZMod 2932031007403) ^ (4161790 + 4161790 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 4161790 * (3 : ZMod 2932031007403) ^ 4161790 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4161790] <;> rfl
  have h16647160 : (3 : ZMod 2932031007403) ^ (16647160 : ℕ) = 1940618990651 := calc
    _ = (3 : ZMod 2932031007403) ^ (8323580 + 8323580 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 8323580 * (3 : ZMod 2932031007403) ^ 8323580 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8323580] <;> rfl
  have h33294320 : (3 : ZMod 2932031007403) ^ (33294320 : ℕ) = 657952052077 := calc
    _ = (3 : ZMod 2932031007403) ^ (16647160 + 16647160 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 16647160 * (3 : ZMod 2932031007403) ^ 16647160 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h16647160] <;> rfl
  have h66588640 : (3 : ZMod 2932031007403) ^ (66588640 : ℕ) = 1482254691122 := calc
    _ = (3 : ZMod 2932031007403) ^ (33294320 + 33294320 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 33294320 * (3 : ZMod 2932031007403) ^ 33294320 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h33294320] <;> rfl
  have h133177280 : (3 : ZMod 2932031007403) ^ (133177280 : ℕ) = 599416419231 := calc
    _ = (3 : ZMod 2932031007403) ^ (66588640 + 66588640 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 66588640 * (3 : ZMod 2932031007403) ^ 66588640 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h66588640] <;> rfl
  have h266354560 : (3 : ZMod 2932031007403) ^ (266354560 : ℕ) = 772478698566 := calc
    _ = (3 : ZMod 2932031007403) ^ (133177280 + 133177280 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 133177280 * (3 : ZMod 2932031007403) ^ 133177280 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h133177280] <;> rfl
  have h532709121 : (3 : ZMod 2932031007403) ^ (532709121 : ℕ) = 1787387455853 := calc
    _ = (3 : ZMod 2932031007403) ^ (266354560 + 266354560 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 266354560 * (3 : ZMod 2932031007403) ^ 266354560 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h266354560] <;> rfl
  have h1065418243 : (3 : ZMod 2932031007403) ^ (1065418243 : ℕ) = 1380769448477 := calc
    _ = (3 : ZMod 2932031007403) ^ (532709121 + 532709121 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 532709121 * (3 : ZMod 2932031007403) ^ 532709121 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h532709121] <;> rfl
  have h2130836487 : (3 : ZMod 2932031007403) ^ (2130836487 : ℕ) = 98188001669 := calc
    _ = (3 : ZMod 2932031007403) ^ (1065418243 + 1065418243 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1065418243 * (3 : ZMod 2932031007403) ^ 1065418243 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1065418243] <;> rfl
  have h4261672975 : (3 : ZMod 2932031007403) ^ (4261672975 : ℕ) = 1024571176292 := calc
    _ = (3 : ZMod 2932031007403) ^ (2130836487 + 2130836487 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2130836487 * (3 : ZMod 2932031007403) ^ 2130836487 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2130836487] <;> rfl
  have h8523345951 : (3 : ZMod 2932031007403) ^ (8523345951 : ℕ) = 1235769803227 := calc
    _ = (3 : ZMod 2932031007403) ^ (4261672975 + 4261672975 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 4261672975 * (3 : ZMod 2932031007403) ^ 4261672975 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4261672975] <;> rfl
  have h17046691903 : (3 : ZMod 2932031007403) ^ (17046691903 : ℕ) = 1333845641638 := calc
    _ = (3 : ZMod 2932031007403) ^ (8523345951 + 8523345951 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 8523345951 * (3 : ZMod 2932031007403) ^ 8523345951 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8523345951] <;> rfl
  have h34093383807 : (3 : ZMod 2932031007403) ^ (34093383807 : ℕ) = 2863311530667 := calc
    _ = (3 : ZMod 2932031007403) ^ (17046691903 + 17046691903 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 17046691903 * (3 : ZMod 2932031007403) ^ 17046691903 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h17046691903] <;> rfl
  have h68186767614 : (3 : ZMod 2932031007403) ^ (68186767614 : ℕ) = 2931494136491 := calc
    _ = (3 : ZMod 2932031007403) ^ (34093383807 + 34093383807 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 34093383807 * (3 : ZMod 2932031007403) ^ 34093383807 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h34093383807] <;> rfl
  exact h68186767614

private theorem mod_2932031007403_23086858326 : (3 : ZMod 2932031007403) ^ (23086858326 : ℕ) = 1610672779439 := by
  have h1 : (3 : ZMod 2932031007403) ^ (1 : ℕ) = 3 := rfl
  have h2 : (3 : ZMod 2932031007403) ^ (2 : ℕ) = 9 := calc
    _ = (3 : ZMod 2932031007403) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1 * (3 : ZMod 2932031007403) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h5 : (3 : ZMod 2932031007403) ^ (5 : ℕ) = 243 := calc
    _ = (3 : ZMod 2932031007403) ^ (2 + 2 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2 * (3 : ZMod 2932031007403) ^ 2 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h10 : (3 : ZMod 2932031007403) ^ (10 : ℕ) = 59049 := calc
    _ = (3 : ZMod 2932031007403) ^ (5 + 5 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 5 * (3 : ZMod 2932031007403) ^ 5 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5] <;> rfl
  have h21 : (3 : ZMod 2932031007403) ^ (21 : ℕ) = 10460353203 := calc
    _ = (3 : ZMod 2932031007403) ^ (10 + 10 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 10 * (3 : ZMod 2932031007403) ^ 10 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h10] <;> rfl
  have h43 : (3 : ZMod 2932031007403) ^ (43 : ℕ) = 2197571592560 := calc
    _ = (3 : ZMod 2932031007403) ^ (21 + 21 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 21 * (3 : ZMod 2932031007403) ^ 21 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h21] <;> rfl
  have h86 : (3 : ZMod 2932031007403) ^ (86 : ℕ) = 907516688497 := calc
    _ = (3 : ZMod 2932031007403) ^ (43 + 43 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 43 * (3 : ZMod 2932031007403) ^ 43 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h43] <;> rfl
  have h172 : (3 : ZMod 2932031007403) ^ (172 : ℕ) = 337224863607 := calc
    _ = (3 : ZMod 2932031007403) ^ (86 + 86 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 86 * (3 : ZMod 2932031007403) ^ 86 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h86] <;> rfl
  have h344 : (3 : ZMod 2932031007403) ^ (344 : ℕ) = 1130610601835 := calc
    _ = (3 : ZMod 2932031007403) ^ (172 + 172 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 172 * (3 : ZMod 2932031007403) ^ 172 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h172] <;> rfl
  have h688 : (3 : ZMod 2932031007403) ^ (688 : ℕ) = 651604649220 := calc
    _ = (3 : ZMod 2932031007403) ^ (344 + 344 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 344 * (3 : ZMod 2932031007403) ^ 344 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h344] <;> rfl
  have h1376 : (3 : ZMod 2932031007403) ^ (1376 : ℕ) = 2628324795680 := calc
    _ = (3 : ZMod 2932031007403) ^ (688 + 688 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 688 * (3 : ZMod 2932031007403) ^ 688 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h688] <;> rfl
  have h2752 : (3 : ZMod 2932031007403) ^ (2752 : ℕ) = 433222029498 := calc
    _ = (3 : ZMod 2932031007403) ^ (1376 + 1376 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1376 * (3 : ZMod 2932031007403) ^ 1376 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1376] <;> rfl
  have h5504 : (3 : ZMod 2932031007403) ^ (5504 : ℕ) = 907882697472 := calc
    _ = (3 : ZMod 2932031007403) ^ (2752 + 2752 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2752 * (3 : ZMod 2932031007403) ^ 2752 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2752] <;> rfl
  have h11008 : (3 : ZMod 2932031007403) ^ (11008 : ℕ) = 2892242187285 := calc
    _ = (3 : ZMod 2932031007403) ^ (5504 + 5504 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 5504 * (3 : ZMod 2932031007403) ^ 5504 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5504] <;> rfl
  have h22017 : (3 : ZMod 2932031007403) ^ (22017 : ℕ) = 1223919570577 := calc
    _ = (3 : ZMod 2932031007403) ^ (11008 + 11008 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 11008 * (3 : ZMod 2932031007403) ^ 11008 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h11008] <;> rfl
  have h44034 : (3 : ZMod 2932031007403) ^ (44034 : ℕ) = 1157714956067 := calc
    _ = (3 : ZMod 2932031007403) ^ (22017 + 22017 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 22017 * (3 : ZMod 2932031007403) ^ 22017 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h22017] <;> rfl
  have h88069 : (3 : ZMod 2932031007403) ^ (88069 : ℕ) = 1963717329232 := calc
    _ = (3 : ZMod 2932031007403) ^ (44034 + 44034 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 44034 * (3 : ZMod 2932031007403) ^ 44034 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h44034] <;> rfl
  have h176138 : (3 : ZMod 2932031007403) ^ (176138 : ℕ) = 2223489271459 := calc
    _ = (3 : ZMod 2932031007403) ^ (88069 + 88069 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 88069 * (3 : ZMod 2932031007403) ^ 88069 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h88069] <;> rfl
  have h352277 : (3 : ZMod 2932031007403) ^ (352277 : ℕ) = 2242336380093 := calc
    _ = (3 : ZMod 2932031007403) ^ (176138 + 176138 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 176138 * (3 : ZMod 2932031007403) ^ 176138 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h176138] <;> rfl
  have h704555 : (3 : ZMod 2932031007403) ^ (704555 : ℕ) = 2319836216434 := calc
    _ = (3 : ZMod 2932031007403) ^ (352277 + 352277 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 352277 * (3 : ZMod 2932031007403) ^ 352277 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h352277] <;> rfl
  have h1409110 : (3 : ZMod 2932031007403) ^ (1409110 : ℕ) = 1296047009426 := calc
    _ = (3 : ZMod 2932031007403) ^ (704555 + 704555 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 704555 * (3 : ZMod 2932031007403) ^ 704555 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h704555] <;> rfl
  have h2818220 : (3 : ZMod 2932031007403) ^ (2818220 : ℕ) = 999799506710 := calc
    _ = (3 : ZMod 2932031007403) ^ (1409110 + 1409110 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1409110 * (3 : ZMod 2932031007403) ^ 1409110 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1409110] <;> rfl
  have h5636440 : (3 : ZMod 2932031007403) ^ (5636440 : ℕ) = 2528958956545 := calc
    _ = (3 : ZMod 2932031007403) ^ (2818220 + 2818220 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2818220 * (3 : ZMod 2932031007403) ^ 2818220 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2818220] <;> rfl
  have h11272880 : (3 : ZMod 2932031007403) ^ (11272880 : ℕ) = 1284960799193 := calc
    _ = (3 : ZMod 2932031007403) ^ (5636440 + 5636440 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 5636440 * (3 : ZMod 2932031007403) ^ 5636440 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5636440] <;> rfl
  have h22545760 : (3 : ZMod 2932031007403) ^ (22545760 : ℕ) = 2863708185251 := calc
    _ = (3 : ZMod 2932031007403) ^ (11272880 + 11272880 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 11272880 * (3 : ZMod 2932031007403) ^ 11272880 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h11272880] <;> rfl
  have h45091520 : (3 : ZMod 2932031007403) ^ (45091520 : ℕ) = 242100915265 := calc
    _ = (3 : ZMod 2932031007403) ^ (22545760 + 22545760 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 22545760 * (3 : ZMod 2932031007403) ^ 22545760 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h22545760] <;> rfl
  have h90183040 : (3 : ZMod 2932031007403) ^ (90183040 : ℕ) = 2777638058885 := calc
    _ = (3 : ZMod 2932031007403) ^ (45091520 + 45091520 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 45091520 * (3 : ZMod 2932031007403) ^ 45091520 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h45091520] <;> rfl
  have h180366080 : (3 : ZMod 2932031007403) ^ (180366080 : ℕ) = 1806884954985 := calc
    _ = (3 : ZMod 2932031007403) ^ (90183040 + 90183040 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 90183040 * (3 : ZMod 2932031007403) ^ 90183040 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h90183040] <;> rfl
  have h360732161 : (3 : ZMod 2932031007403) ^ (360732161 : ℕ) = 2061299430298 := calc
    _ = (3 : ZMod 2932031007403) ^ (180366080 + 180366080 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 180366080 * (3 : ZMod 2932031007403) ^ 180366080 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h180366080] <;> rfl
  have h721464322 : (3 : ZMod 2932031007403) ^ (721464322 : ℕ) = 344174109802 := calc
    _ = (3 : ZMod 2932031007403) ^ (360732161 + 360732161 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 360732161 * (3 : ZMod 2932031007403) ^ 360732161 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h360732161] <;> rfl
  have h1442928645 : (3 : ZMod 2932031007403) ^ (1442928645 : ℕ) = 56069042178 := calc
    _ = (3 : ZMod 2932031007403) ^ (721464322 + 721464322 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 721464322 * (3 : ZMod 2932031007403) ^ 721464322 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h721464322] <;> rfl
  have h2885857290 : (3 : ZMod 2932031007403) ^ (2885857290 : ℕ) = 2502460434121 := calc
    _ = (3 : ZMod 2932031007403) ^ (1442928645 + 1442928645 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1442928645 * (3 : ZMod 2932031007403) ^ 1442928645 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1442928645] <;> rfl
  have h5771714581 : (3 : ZMod 2932031007403) ^ (5771714581 : ℕ) = 2659613328016 := calc
    _ = (3 : ZMod 2932031007403) ^ (2885857290 + 2885857290 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2885857290 * (3 : ZMod 2932031007403) ^ 2885857290 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2885857290] <;> rfl
  have h11543429163 : (3 : ZMod 2932031007403) ^ (11543429163 : ℕ) = 499305859033 := calc
    _ = (3 : ZMod 2932031007403) ^ (5771714581 + 5771714581 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 5771714581 * (3 : ZMod 2932031007403) ^ 5771714581 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h5771714581] <;> rfl
  have h23086858326 : (3 : ZMod 2932031007403) ^ (23086858326 : ℕ) = 1610672779439 := calc
    _ = (3 : ZMod 2932031007403) ^ (11543429163 + 11543429163 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 11543429163 * (3 : ZMod 2932031007403) ^ 11543429163 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h11543429163] <;> rfl
  exact h23086858326

private theorem mod_2932031007403_8700388746 : (3 : ZMod 2932031007403) ^ (8700388746 : ℕ) = 1777987394008 := by
  have h1 : (3 : ZMod 2932031007403) ^ (1 : ℕ) = 3 := rfl
  have h2 : (3 : ZMod 2932031007403) ^ (2 : ℕ) = 9 := calc
    _ = (3 : ZMod 2932031007403) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1 * (3 : ZMod 2932031007403) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h4 : (3 : ZMod 2932031007403) ^ (4 : ℕ) = 81 := calc
    _ = (3 : ZMod 2932031007403) ^ (2 + 2 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2 * (3 : ZMod 2932031007403) ^ 2 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h8 : (3 : ZMod 2932031007403) ^ (8 : ℕ) = 6561 := calc
    _ = (3 : ZMod 2932031007403) ^ (4 + 4 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 4 * (3 : ZMod 2932031007403) ^ 4 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4] <;> rfl
  have h16 : (3 : ZMod 2932031007403) ^ (16 : ℕ) = 43046721 := calc
    _ = (3 : ZMod 2932031007403) ^ (8 + 8 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 8 * (3 : ZMod 2932031007403) ^ 8 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8] <;> rfl
  have h32 : (3 : ZMod 2932031007403) ^ (32 : ℕ) = 2908623180548 := calc
    _ = (3 : ZMod 2932031007403) ^ (16 + 16 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 16 * (3 : ZMod 2932031007403) ^ 16 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h16] <;> rfl
  have h64 : (3 : ZMod 2932031007403) ^ (64 : ℕ) = 2524851837293 := calc
    _ = (3 : ZMod 2932031007403) ^ (32 + 32 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 32 * (3 : ZMod 2932031007403) ^ 32 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h32] <;> rfl
  have h129 : (3 : ZMod 2932031007403) ^ (129 : ℕ) = 2004385295150 := calc
    _ = (3 : ZMod 2932031007403) ^ (64 + 64 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 64 * (3 : ZMod 2932031007403) ^ 64 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h64] <;> rfl
  have h259 : (3 : ZMod 2932031007403) ^ (259 : ℕ) = 2891182595817 := calc
    _ = (3 : ZMod 2932031007403) ^ (129 + 129 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 129 * (3 : ZMod 2932031007403) ^ 129 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h129] <;> rfl
  have h518 : (3 : ZMod 2932031007403) ^ (518 : ℕ) = 1318425681320 := calc
    _ = (3 : ZMod 2932031007403) ^ (259 + 259 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 259 * (3 : ZMod 2932031007403) ^ 259 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h259] <;> rfl
  have h1037 : (3 : ZMod 2932031007403) ^ (1037 : ℕ) = 669293342933 := calc
    _ = (3 : ZMod 2932031007403) ^ (518 + 518 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 518 * (3 : ZMod 2932031007403) ^ 518 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h518] <;> rfl
  have h2074 : (3 : ZMod 2932031007403) ^ (2074 : ℕ) = 2191128776616 := calc
    _ = (3 : ZMod 2932031007403) ^ (1037 + 1037 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1037 * (3 : ZMod 2932031007403) ^ 1037 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1037] <;> rfl
  have h4148 : (3 : ZMod 2932031007403) ^ (4148 : ℕ) = 496587097141 := calc
    _ = (3 : ZMod 2932031007403) ^ (2074 + 2074 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2074 * (3 : ZMod 2932031007403) ^ 2074 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2074] <;> rfl
  have h8297 : (3 : ZMod 2932031007403) ^ (8297 : ℕ) = 1485452675261 := calc
    _ = (3 : ZMod 2932031007403) ^ (4148 + 4148 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 4148 * (3 : ZMod 2932031007403) ^ 4148 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4148] <;> rfl
  have h16594 : (3 : ZMod 2932031007403) ^ (16594 : ℕ) = 2877575977385 := calc
    _ = (3 : ZMod 2932031007403) ^ (8297 + 8297 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 8297 * (3 : ZMod 2932031007403) ^ 8297 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8297] <;> rfl
  have h33189 : (3 : ZMod 2932031007403) ^ (33189 : ℕ) = 652413541335 := calc
    _ = (3 : ZMod 2932031007403) ^ (16594 + 16594 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 16594 * (3 : ZMod 2932031007403) ^ 16594 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h16594] <;> rfl
  have h66378 : (3 : ZMod 2932031007403) ^ (66378 : ℕ) = 2213991529952 := calc
    _ = (3 : ZMod 2932031007403) ^ (33189 + 33189 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 33189 * (3 : ZMod 2932031007403) ^ 33189 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h33189] <;> rfl
  have h132757 : (3 : ZMod 2932031007403) ^ (132757 : ℕ) = 629915972004 := calc
    _ = (3 : ZMod 2932031007403) ^ (66378 + 66378 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 66378 * (3 : ZMod 2932031007403) ^ 66378 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h66378] <;> rfl
  have h265514 : (3 : ZMod 2932031007403) ^ (265514 : ℕ) = 1849706813595 := calc
    _ = (3 : ZMod 2932031007403) ^ (132757 + 132757 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 132757 * (3 : ZMod 2932031007403) ^ 132757 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h132757] <;> rfl
  have h531029 : (3 : ZMod 2932031007403) ^ (531029 : ℕ) = 2503308999447 := calc
    _ = (3 : ZMod 2932031007403) ^ (265514 + 265514 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 265514 * (3 : ZMod 2932031007403) ^ 265514 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h265514] <;> rfl
  have h1062059 : (3 : ZMod 2932031007403) ^ (1062059 : ℕ) = 277560285772 := calc
    _ = (3 : ZMod 2932031007403) ^ (531029 + 531029 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 531029 * (3 : ZMod 2932031007403) ^ 531029 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h531029] <;> rfl
  have h2124118 : (3 : ZMod 2932031007403) ^ (2124118 : ℕ) = 2653512986017 := calc
    _ = (3 : ZMod 2932031007403) ^ (1062059 + 1062059 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1062059 * (3 : ZMod 2932031007403) ^ 1062059 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1062059] <;> rfl
  have h4248236 : (3 : ZMod 2932031007403) ^ (4248236 : ℕ) = 1178911023497 := calc
    _ = (3 : ZMod 2932031007403) ^ (2124118 + 2124118 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2124118 * (3 : ZMod 2932031007403) ^ 2124118 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2124118] <;> rfl
  have h8496473 : (3 : ZMod 2932031007403) ^ (8496473 : ℕ) = 2332474718009 := calc
    _ = (3 : ZMod 2932031007403) ^ (4248236 + 4248236 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 4248236 * (3 : ZMod 2932031007403) ^ 4248236 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4248236] <;> rfl
  have h16992946 : (3 : ZMod 2932031007403) ^ (16992946 : ℕ) = 1888335810978 := calc
    _ = (3 : ZMod 2932031007403) ^ (8496473 + 8496473 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 8496473 * (3 : ZMod 2932031007403) ^ 8496473 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8496473] <;> rfl
  have h33985893 : (3 : ZMod 2932031007403) ^ (33985893 : ℕ) = 1942478543275 := calc
    _ = (3 : ZMod 2932031007403) ^ (16992946 + 16992946 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 16992946 * (3 : ZMod 2932031007403) ^ 16992946 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h16992946] <;> rfl
  have h67971787 : (3 : ZMod 2932031007403) ^ (67971787 : ℕ) = 2064044657613 := calc
    _ = (3 : ZMod 2932031007403) ^ (33985893 + 33985893 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 33985893 * (3 : ZMod 2932031007403) ^ 33985893 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h33985893] <;> rfl
  have h135943574 : (3 : ZMod 2932031007403) ^ (135943574 : ℕ) = 1616478399591 := calc
    _ = (3 : ZMod 2932031007403) ^ (67971787 + 67971787 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 67971787 * (3 : ZMod 2932031007403) ^ 67971787 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h67971787] <;> rfl
  have h271887148 : (3 : ZMod 2932031007403) ^ (271887148 : ℕ) = 783110991624 := calc
    _ = (3 : ZMod 2932031007403) ^ (135943574 + 135943574 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 135943574 * (3 : ZMod 2932031007403) ^ 135943574 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h135943574] <;> rfl
  have h543774296 : (3 : ZMod 2932031007403) ^ (543774296 : ℕ) = 1189180332572 := calc
    _ = (3 : ZMod 2932031007403) ^ (271887148 + 271887148 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 271887148 * (3 : ZMod 2932031007403) ^ 271887148 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h271887148] <;> rfl
  have h1087548593 : (3 : ZMod 2932031007403) ^ (1087548593 : ℕ) = 2768918601100 := calc
    _ = (3 : ZMod 2932031007403) ^ (543774296 + 543774296 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 543774296 * (3 : ZMod 2932031007403) ^ 543774296 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h543774296] <;> rfl
  have h2175097186 : (3 : ZMod 2932031007403) ^ (2175097186 : ℕ) = 548242666629 := calc
    _ = (3 : ZMod 2932031007403) ^ (1087548593 + 1087548593 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1087548593 * (3 : ZMod 2932031007403) ^ 1087548593 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1087548593] <;> rfl
  have h4350194373 : (3 : ZMod 2932031007403) ^ (4350194373 : ℕ) = 27470285112 := calc
    _ = (3 : ZMod 2932031007403) ^ (2175097186 + 2175097186 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2175097186 * (3 : ZMod 2932031007403) ^ 2175097186 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2175097186] <;> rfl
  have h8700388746 : (3 : ZMod 2932031007403) ^ (8700388746 : ℕ) = 1777987394008 := calc
    _ = (3 : ZMod 2932031007403) ^ (4350194373 + 4350194373 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 4350194373 * (3 : ZMod 2932031007403) ^ 4350194373 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4350194373] <;> rfl
  exact h8700388746

private theorem mod_2932031007403_541064958 : (3 : ZMod 2932031007403) ^ (541064958 : ℕ) = 2145654789947 := by
  have h1 : (3 : ZMod 2932031007403) ^ (1 : ℕ) = 3 := rfl
  have h2 : (3 : ZMod 2932031007403) ^ (2 : ℕ) = 9 := calc
    _ = (3 : ZMod 2932031007403) ^ (1 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1 * (3 : ZMod 2932031007403) ^ 1 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1] <;> rfl
  have h4 : (3 : ZMod 2932031007403) ^ (4 : ℕ) = 81 := calc
    _ = (3 : ZMod 2932031007403) ^ (2 + 2 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2 * (3 : ZMod 2932031007403) ^ 2 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2] <;> rfl
  have h8 : (3 : ZMod 2932031007403) ^ (8 : ℕ) = 6561 := calc
    _ = (3 : ZMod 2932031007403) ^ (4 + 4 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 4 * (3 : ZMod 2932031007403) ^ 4 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4] <;> rfl
  have h16 : (3 : ZMod 2932031007403) ^ (16 : ℕ) = 43046721 := calc
    _ = (3 : ZMod 2932031007403) ^ (8 + 8 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 8 * (3 : ZMod 2932031007403) ^ 8 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8] <;> rfl
  have h32 : (3 : ZMod 2932031007403) ^ (32 : ℕ) = 2908623180548 := calc
    _ = (3 : ZMod 2932031007403) ^ (16 + 16 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 16 * (3 : ZMod 2932031007403) ^ 16 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h16] <;> rfl
  have h64 : (3 : ZMod 2932031007403) ^ (64 : ℕ) = 2524851837293 := calc
    _ = (3 : ZMod 2932031007403) ^ (32 + 32 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 32 * (3 : ZMod 2932031007403) ^ 32 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h32] <;> rfl
  have h128 : (3 : ZMod 2932031007403) ^ (128 : ℕ) = 1645472100851 := calc
    _ = (3 : ZMod 2932031007403) ^ (64 + 64 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 64 * (3 : ZMod 2932031007403) ^ 64 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h64] <;> rfl
  have h257 : (3 : ZMod 2932031007403) ^ (257 : ℕ) = 2275929848915 := calc
    _ = (3 : ZMod 2932031007403) ^ (128 + 128 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 128 * (3 : ZMod 2932031007403) ^ 128 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h128] <;> rfl
  have h515 : (3 : ZMod 2932031007403) ^ (515 : ℕ) = 2437892883118 := calc
    _ = (3 : ZMod 2932031007403) ^ (257 + 257 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 257 * (3 : ZMod 2932031007403) ^ 257 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h257] <;> rfl
  have h1031 : (3 : ZMod 2932031007403) ^ (1031 : ℕ) = 1730373973287 := calc
    _ = (3 : ZMod 2932031007403) ^ (515 + 515 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 515 * (3 : ZMod 2932031007403) ^ 515 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h515] <;> rfl
  have h2063 : (3 : ZMod 2932031007403) ^ (2063 : ℕ) = 2223378597347 := calc
    _ = (3 : ZMod 2932031007403) ^ (1031 + 1031 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1031 * (3 : ZMod 2932031007403) ^ 1031 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1031] <;> rfl
  have h4127 : (3 : ZMod 2932031007403) ^ (4127 : ℕ) = 1348516363337 := calc
    _ = (3 : ZMod 2932031007403) ^ (2063 + 2063 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2063 * (3 : ZMod 2932031007403) ^ 2063 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2063] <;> rfl
  have h8255 : (3 : ZMod 2932031007403) ^ (8255 : ℕ) = 2360550149634 := calc
    _ = (3 : ZMod 2932031007403) ^ (4127 + 4127 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 4127 * (3 : ZMod 2932031007403) ^ 4127 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4127] <;> rfl
  have h16511 : (3 : ZMod 2932031007403) ^ (16511 : ℕ) = 1490750281958 := calc
    _ = (3 : ZMod 2932031007403) ^ (8255 + 8255 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 8255 * (3 : ZMod 2932031007403) ^ 8255 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8255] <;> rfl
  have h33023 : (3 : ZMod 2932031007403) ^ (33023 : ℕ) = 1657464492721 := calc
    _ = (3 : ZMod 2932031007403) ^ (16511 + 16511 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 16511 * (3 : ZMod 2932031007403) ^ 16511 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h16511] <;> rfl
  have h66047 : (3 : ZMod 2932031007403) ^ (66047 : ℕ) = 2588039755995 := calc
    _ = (3 : ZMod 2932031007403) ^ (33023 + 33023 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 33023 * (3 : ZMod 2932031007403) ^ 33023 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h33023] <;> rfl
  have h132095 : (3 : ZMod 2932031007403) ^ (132095 : ℕ) = 636386703270 := calc
    _ = (3 : ZMod 2932031007403) ^ (66047 + 66047 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 66047 * (3 : ZMod 2932031007403) ^ 66047 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h66047] <;> rfl
  have h264191 : (3 : ZMod 2932031007403) ^ (264191 : ℕ) = 1335656567144 := calc
    _ = (3 : ZMod 2932031007403) ^ (132095 + 132095 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 132095 * (3 : ZMod 2932031007403) ^ 132095 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h132095] <;> rfl
  have h528383 : (3 : ZMod 2932031007403) ^ (528383 : ℕ) = 2134592167990 := calc
    _ = (3 : ZMod 2932031007403) ^ (264191 + 264191 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 264191 * (3 : ZMod 2932031007403) ^ 264191 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h264191] <;> rfl
  have h1056767 : (3 : ZMod 2932031007403) ^ (1056767 : ℕ) = 1834373138583 := calc
    _ = (3 : ZMod 2932031007403) ^ (528383 + 528383 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 528383 * (3 : ZMod 2932031007403) ^ 528383 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h528383] <;> rfl
  have h2113534 : (3 : ZMod 2932031007403) ^ (2113534 : ℕ) = 2624461180322 := calc
    _ = (3 : ZMod 2932031007403) ^ (1056767 + 1056767 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 1056767 * (3 : ZMod 2932031007403) ^ 1056767 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h1056767] <;> rfl
  have h4227069 : (3 : ZMod 2932031007403) ^ (4227069 : ℕ) = 1511212937122 := calc
    _ = (3 : ZMod 2932031007403) ^ (2113534 + 2113534 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 2113534 * (3 : ZMod 2932031007403) ^ 2113534 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h2113534] <;> rfl
  have h8454139 : (3 : ZMod 2932031007403) ^ (8454139 : ℕ) = 1757052431947 := calc
    _ = (3 : ZMod 2932031007403) ^ (4227069 + 4227069 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 4227069 * (3 : ZMod 2932031007403) ^ 4227069 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h4227069] <;> rfl
  have h16908279 : (3 : ZMod 2932031007403) ^ (16908279 : ℕ) = 149442547351 := calc
    _ = (3 : ZMod 2932031007403) ^ (8454139 + 8454139 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 8454139 * (3 : ZMod 2932031007403) ^ 8454139 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h8454139] <;> rfl
  have h33816559 : (3 : ZMod 2932031007403) ^ (33816559 : ℕ) = 2768705855752 := calc
    _ = (3 : ZMod 2932031007403) ^ (16908279 + 16908279 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 16908279 * (3 : ZMod 2932031007403) ^ 16908279 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h16908279] <;> rfl
  have h67633119 : (3 : ZMod 2932031007403) ^ (67633119 : ℕ) = 1902732430908 := calc
    _ = (3 : ZMod 2932031007403) ^ (33816559 + 33816559 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 33816559 * (3 : ZMod 2932031007403) ^ 33816559 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h33816559] <;> rfl
  have h135266239 : (3 : ZMod 2932031007403) ^ (135266239 : ℕ) = 1477710858262 := calc
    _ = (3 : ZMod 2932031007403) ^ (67633119 + 67633119 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 67633119 * (3 : ZMod 2932031007403) ^ 67633119 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h67633119] <;> rfl
  have h270532479 : (3 : ZMod 2932031007403) ^ (270532479 : ℕ) = 1694662155673 := calc
    _ = (3 : ZMod 2932031007403) ^ (135266239 + 135266239 + 1 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 135266239 * (3 : ZMod 2932031007403) ^ 135266239 * (3 : ZMod 2932031007403) := by simp only [pow_add, pow_one]
    _ = _ := by rw [h135266239] <;> rfl
  have h541064958 : (3 : ZMod 2932031007403) ^ (541064958 : ℕ) = 2145654789947 := calc
    _ = (3 : ZMod 2932031007403) ^ (270532479 + 270532479 : ℕ) := congrArg (fun e : ℕ => (3 : ZMod 2932031007403) ^ e) (by rfl)
    _ = (3 : ZMod 2932031007403) ^ 270532479 * (3 : ZMod 2932031007403) ^ 270532479 := by simp only [pow_add, pow_one]
    _ = _ := by rw [h270532479] <;> rfl
  exact h541064958

private theorem prime2932031007403 : Nat.Prime 2932031007403 := by
  apply lucas_primality 2932031007403 (3 : ZMod 2932031007403)
  · exact mod_2932031007403_2932031007402
  · intro q hprime hdvd
    change q ∣ 2932031007402 at hdvd
    rw [show (2932031007402 : ℕ) = 2 * 3 * 7 * 7 * 43 * 127 * 337 * 5419 by rfl] at hdvd
    simp only [hprime.dvd_mul, Nat.prime_dvd_prime_iff_eq hprime prime2, Nat.prime_dvd_prime_iff_eq hprime prime3, Nat.prime_dvd_prime_iff_eq hprime prime7, Nat.prime_dvd_prime_iff_eq hprime prime43, Nat.prime_dvd_prime_iff_eq hprime prime127, Nat.prime_dvd_prime_iff_eq hprime prime337, Nat.prime_dvd_prime_iff_eq hprime prime5419] at hdvd
    rcases hdvd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · change (3 : ZMod 2932031007403) ^ (1466015503701 : ℕ) ≠ 1
      rw [mod_2932031007403_1466015503701]
      decide +kernel
    · change (3 : ZMod 2932031007403) ^ (977343669134 : ℕ) ≠ 1
      rw [mod_2932031007403_977343669134]
      decide +kernel
    · change (3 : ZMod 2932031007403) ^ (418861572486 : ℕ) ≠ 1
      rw [mod_2932031007403_418861572486]
      decide +kernel
    · change (3 : ZMod 2932031007403) ^ (418861572486 : ℕ) ≠ 1
      rw [mod_2932031007403_418861572486]
      decide +kernel
    · change (3 : ZMod 2932031007403) ^ (68186767614 : ℕ) ≠ 1
      rw [mod_2932031007403_68186767614]
      decide +kernel
    · change (3 : ZMod 2932031007403) ^ (23086858326 : ℕ) ≠ 1
      rw [mod_2932031007403_23086858326]
      decide +kernel
    · change (3 : ZMod 2932031007403) ^ (8700388746 : ℕ) ≠ 1
      rw [mod_2932031007403_8700388746]
      decide +kernel
    · change (3 : ZMod 2932031007403) ^ (541064958 : ℕ) ≠ 1
      rw [mod_2932031007403_541064958]
      decide +kernel

private theorem wPrime43 : Nat.Prime ((2 ^ 43 + 1) / 3) := by
  change Nat.Prime 2932031007403
  exact prime2932031007403

private theorem wPrime47 : ¬ Nat.Prime ((2 ^ 47 + 1) / 3) := by
  change ¬ Nat.Prime 46912496118443
  exact Nat.not_prime_of_dvd_of_lt (m := 283) (by norm_num) (by norm_num) (by norm_num)

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under wa/b35-wagstaff-primes-count-p-le-50/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Count of Prime Exponents 5 ≤ p ≤ 50 Producing a Wagstaff Prime (2^p + 1)/3 (`#{5 <= p <= 50 prime : Prime ((2^p + 1)/3)} = C = 9`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 5 50).filter (fun p => p.Prime ∧ Nat.Prime ((2 ^ p + 1) / 3))).card : ℝ) = C

theorem target_bound : target_pred (9) := by
  unfold target_pred
  have hcount : ((Finset.Icc 5 50).filter (fun p => p.Prime ∧ Nat.Prime ((2 ^ p + 1) / 3))).card = 9 := by
    have hset : (Finset.Icc 5 50).filter (fun p => p.Prime ∧ Nat.Prime ((2 ^ p + 1) / 3)) = {5, 7, 11, 13, 17, 19, 23, 31, 43} := by
      apply Finset.Subset.antisymm
      · intro p hp
        obtain ⟨hinterval, htest⟩ := Finset.mem_filter.mp hp
        fin_cases hinterval <;> (try simp only [wPrime5, wPrime7, wPrime11, wPrime13, wPrime17, wPrime19, wPrime23, wPrime29, wPrime31, wPrime37, wPrime41, wPrime43, wPrime47] at htest) <;> (try norm_num at htest) <;> norm_num [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      · intro p hp
        fin_cases hp <;> simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, wPrime5, wPrime7, wPrime11, wPrime13, wPrime17, wPrime19, wPrime23, wPrime29, wPrime31, wPrime37, wPrime41, wPrime43, wPrime47] <;> norm_num
    rw [hset]
    decide +kernel
  rw [hcount]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
