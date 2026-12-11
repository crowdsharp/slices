import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Logarithmic Fundamental-Solution Floor log(x₁) ≥ C for Pell's Equation x² − 94y² = 1 (`forall x, y >= 1, x^2 - 94 * y^2 = 1 -> log(x) >= C  (log 2143295 = 14.577855...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ x ^ 2 = 94 * y ^ 2 + 1 → C ≤ Real.log (x : ℝ)

end SharpBounds

namespace SharpBounds
private theorem six_dvd (x y : ℕ) (h : x^2 = 94*y^2+1) : 6 ∣ y := by
  have h3 : y % 3 = 0 := by
    have hh := congrArg (fun n : ℕ => n%3) h
    change x^2%3 = (94*y^2+1)%3 at hh
    rw [Nat.add_mod, Nat.mul_mod 94 (y^2) 3, Nat.pow_mod x 2 3, Nat.pow_mod y 2 3] at hh
    have hx := Nat.mod_lt x (by decide : 0 < 3)
    have hy := Nat.mod_lt y (by decide : 0 < 3)
    interval_cases (x % 3) <;> interval_cases (y % 3) <;> norm_num at *
  have h8 : y % 2 = 0 := by
    have hh := congrArg (fun n : ℕ => n%8) h
    change x^2%8 = (94*y^2+1)%8 at hh
    rw [Nat.add_mod, Nat.mul_mod 94 (y^2) 8, Nat.pow_mod x 2 8, Nat.pow_mod y 2 8] at hh
    have hx := Nat.mod_lt x (by decide : 0 < 8)
    have hy := Nat.mod_lt y (by decide : 0 < 8)
    have hy' : (y % 8) % 2 = y % 2 := by omega
    rw [← hy']
    interval_cases (x % 8) <;> interval_cases (y % 8) <;> norm_num at *
  omega

set_option maxHeartbeats 1600000 in
private theorem checkedBlock1 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (1 + i.val))^2 + 1))^2 ≠ (94 * (6 * (1 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock97 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (97 + i.val))^2 + 1))^2 ≠ (94 * (6 * (97 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock193 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (193 + i.val))^2 + 1))^2 ≠ (94 * (6 * (193 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock289 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (289 + i.val))^2 + 1))^2 ≠ (94 * (6 * (289 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock385 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (385 + i.val))^2 + 1))^2 ≠ (94 * (6 * (385 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock481 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (481 + i.val))^2 + 1))^2 ≠ (94 * (6 * (481 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock577 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (577 + i.val))^2 + 1))^2 ≠ (94 * (6 * (577 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock673 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (673 + i.val))^2 + 1))^2 ≠ (94 * (6 * (673 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock769 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (769 + i.val))^2 + 1))^2 ≠ (94 * (6 * (769 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock865 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (865 + i.val))^2 + 1))^2 ≠ (94 * (6 * (865 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock961 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (961 + i.val))^2 + 1))^2 ≠ (94 * (6 * (961 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock1057 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (1057 + i.val))^2 + 1))^2 ≠ (94 * (6 * (1057 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock1153 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (1153 + i.val))^2 + 1))^2 ≠ (94 * (6 * (1153 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock1249 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (1249 + i.val))^2 + 1))^2 ≠ (94 * (6 * (1249 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock1345 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (1345 + i.val))^2 + 1))^2 ≠ (94 * (6 * (1345 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock1441 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (1441 + i.val))^2 + 1))^2 ≠ (94 * (6 * (1441 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock1537 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (1537 + i.val))^2 + 1))^2 ≠ (94 * (6 * (1537 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock1633 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (1633 + i.val))^2 + 1))^2 ≠ (94 * (6 * (1633 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock1729 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (1729 + i.val))^2 + 1))^2 ≠ (94 * (6 * (1729 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock1825 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (1825 + i.val))^2 + 1))^2 ≠ (94 * (6 * (1825 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock1921 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (1921 + i.val))^2 + 1))^2 ≠ (94 * (6 * (1921 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock2017 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (2017 + i.val))^2 + 1))^2 ≠ (94 * (6 * (2017 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock2113 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (2113 + i.val))^2 + 1))^2 ≠ (94 * (6 * (2113 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock2209 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (2209 + i.val))^2 + 1))^2 ≠ (94 * (6 * (2209 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock2305 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (2305 + i.val))^2 + 1))^2 ≠ (94 * (6 * (2305 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock2401 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (2401 + i.val))^2 + 1))^2 ≠ (94 * (6 * (2401 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock2497 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (2497 + i.val))^2 + 1))^2 ≠ (94 * (6 * (2497 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock2593 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (2593 + i.val))^2 + 1))^2 ≠ (94 * (6 * (2593 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock2689 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (2689 + i.val))^2 + 1))^2 ≠ (94 * (6 * (2689 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock2785 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (2785 + i.val))^2 + 1))^2 ≠ (94 * (6 * (2785 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock2881 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (2881 + i.val))^2 + 1))^2 ≠ (94 * (6 * (2881 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock2977 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (2977 + i.val))^2 + 1))^2 ≠ (94 * (6 * (2977 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock3073 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (3073 + i.val))^2 + 1))^2 ≠ (94 * (6 * (3073 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock3169 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (3169 + i.val))^2 + 1))^2 ≠ (94 * (6 * (3169 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock3265 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (3265 + i.val))^2 + 1))^2 ≠ (94 * (6 * (3265 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock3361 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (3361 + i.val))^2 + 1))^2 ≠ (94 * (6 * (3361 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock3457 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (3457 + i.val))^2 + 1))^2 ≠ (94 * (6 * (3457 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock3553 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (3553 + i.val))^2 + 1))^2 ≠ (94 * (6 * (3553 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock3649 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (3649 + i.val))^2 + 1))^2 ≠ (94 * (6 * (3649 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock3745 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (3745 + i.val))^2 + 1))^2 ≠ (94 * (6 * (3745 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock3841 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (3841 + i.val))^2 + 1))^2 ≠ (94 * (6 * (3841 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock3937 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (3937 + i.val))^2 + 1))^2 ≠ (94 * (6 * (3937 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock4033 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (4033 + i.val))^2 + 1))^2 ≠ (94 * (6 * (4033 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock4129 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (4129 + i.val))^2 + 1))^2 ≠ (94 * (6 * (4129 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock4225 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (4225 + i.val))^2 + 1))^2 ≠ (94 * (6 * (4225 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock4321 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (4321 + i.val))^2 + 1))^2 ≠ (94 * (6 * (4321 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock4417 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (4417 + i.val))^2 + 1))^2 ≠ (94 * (6 * (4417 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock4513 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (4513 + i.val))^2 + 1))^2 ≠ (94 * (6 * (4513 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock4609 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (4609 + i.val))^2 + 1))^2 ≠ (94 * (6 * (4609 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock4705 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (4705 + i.val))^2 + 1))^2 ≠ (94 * (6 * (4705 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock4801 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (4801 + i.val))^2 + 1))^2 ≠ (94 * (6 * (4801 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock4897 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (4897 + i.val))^2 + 1))^2 ≠ (94 * (6 * (4897 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock4993 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (4993 + i.val))^2 + 1))^2 ≠ (94 * (6 * (4993 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock5089 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (5089 + i.val))^2 + 1))^2 ≠ (94 * (6 * (5089 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock5185 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (5185 + i.val))^2 + 1))^2 ≠ (94 * (6 * (5185 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock5281 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (5281 + i.val))^2 + 1))^2 ≠ (94 * (6 * (5281 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock5377 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (5377 + i.val))^2 + 1))^2 ≠ (94 * (6 * (5377 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock5473 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (5473 + i.val))^2 + 1))^2 ≠ (94 * (6 * (5473 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock5569 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (5569 + i.val))^2 + 1))^2 ≠ (94 * (6 * (5569 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock5665 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (5665 + i.val))^2 + 1))^2 ≠ (94 * (6 * (5665 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock5761 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (5761 + i.val))^2 + 1))^2 ≠ (94 * (6 * (5761 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock5857 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (5857 + i.val))^2 + 1))^2 ≠ (94 * (6 * (5857 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock5953 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (5953 + i.val))^2 + 1))^2 ≠ (94 * (6 * (5953 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock6049 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (6049 + i.val))^2 + 1))^2 ≠ (94 * (6 * (6049 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock6145 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (6145 + i.val))^2 + 1))^2 ≠ (94 * (6 * (6145 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock6241 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (6241 + i.val))^2 + 1))^2 ≠ (94 * (6 * (6241 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock6337 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (6337 + i.val))^2 + 1))^2 ≠ (94 * (6 * (6337 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock6433 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (6433 + i.val))^2 + 1))^2 ≠ (94 * (6 * (6433 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock6529 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (6529 + i.val))^2 + 1))^2 ≠ (94 * (6 * (6529 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock6625 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (6625 + i.val))^2 + 1))^2 ≠ (94 * (6 * (6625 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock6721 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (6721 + i.val))^2 + 1))^2 ≠ (94 * (6 * (6721 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock6817 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (6817 + i.val))^2 + 1))^2 ≠ (94 * (6 * (6817 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock6913 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (6913 + i.val))^2 + 1))^2 ≠ (94 * (6 * (6913 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock7009 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (7009 + i.val))^2 + 1))^2 ≠ (94 * (6 * (7009 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock7105 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (7105 + i.val))^2 + 1))^2 ≠ (94 * (6 * (7105 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock7201 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (7201 + i.val))^2 + 1))^2 ≠ (94 * (6 * (7201 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock7297 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (7297 + i.val))^2 + 1))^2 ≠ (94 * (6 * (7297 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock7393 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (7393 + i.val))^2 + 1))^2 ≠ (94 * (6 * (7393 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock7489 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (7489 + i.val))^2 + 1))^2 ≠ (94 * (6 * (7489 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock7585 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (7585 + i.val))^2 + 1))^2 ≠ (94 * (6 * (7585 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock7681 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (7681 + i.val))^2 + 1))^2 ≠ (94 * (6 * (7681 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock7777 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (7777 + i.val))^2 + 1))^2 ≠ (94 * (6 * (7777 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock7873 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (7873 + i.val))^2 + 1))^2 ≠ (94 * (6 * (7873 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock7969 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (7969 + i.val))^2 + 1))^2 ≠ (94 * (6 * (7969 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock8065 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (8065 + i.val))^2 + 1))^2 ≠ (94 * (6 * (8065 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock8161 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (8161 + i.val))^2 + 1))^2 ≠ (94 * (6 * (8161 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock8257 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (8257 + i.val))^2 + 1))^2 ≠ (94 * (6 * (8257 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock8353 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (8353 + i.val))^2 + 1))^2 ≠ (94 * (6 * (8353 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock8449 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (8449 + i.val))^2 + 1))^2 ≠ (94 * (6 * (8449 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock8545 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (8545 + i.val))^2 + 1))^2 ≠ (94 * (6 * (8545 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock8641 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (8641 + i.val))^2 + 1))^2 ≠ (94 * (6 * (8641 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock8737 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (8737 + i.val))^2 + 1))^2 ≠ (94 * (6 * (8737 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock8833 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (8833 + i.val))^2 + 1))^2 ≠ (94 * (6 * (8833 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock8929 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (8929 + i.val))^2 + 1))^2 ≠ (94 * (6 * (8929 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock9025 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (9025 + i.val))^2 + 1))^2 ≠ (94 * (6 * (9025 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock9121 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (9121 + i.val))^2 + 1))^2 ≠ (94 * (6 * (9121 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock9217 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (9217 + i.val))^2 + 1))^2 ≠ (94 * (6 * (9217 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock9313 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (9313 + i.val))^2 + 1))^2 ≠ (94 * (6 * (9313 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock9409 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (9409 + i.val))^2 + 1))^2 ≠ (94 * (6 * (9409 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock9505 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (9505 + i.val))^2 + 1))^2 ≠ (94 * (6 * (9505 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock9601 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (9601 + i.val))^2 + 1))^2 ≠ (94 * (6 * (9601 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock9697 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (9697 + i.val))^2 + 1))^2 ≠ (94 * (6 * (9697 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock9793 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (9793 + i.val))^2 + 1))^2 ≠ (94 * (6 * (9793 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock9889 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (9889 + i.val))^2 + 1))^2 ≠ (94 * (6 * (9889 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock9985 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (9985 + i.val))^2 + 1))^2 ≠ (94 * (6 * (9985 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock10081 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (10081 + i.val))^2 + 1))^2 ≠ (94 * (6 * (10081 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock10177 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (10177 + i.val))^2 + 1))^2 ≠ (94 * (6 * (10177 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock10273 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (10273 + i.val))^2 + 1))^2 ≠ (94 * (6 * (10273 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock10369 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (10369 + i.val))^2 + 1))^2 ≠ (94 * (6 * (10369 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock10465 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (10465 + i.val))^2 + 1))^2 ≠ (94 * (6 * (10465 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock10561 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (10561 + i.val))^2 + 1))^2 ≠ (94 * (6 * (10561 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock10657 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (10657 + i.val))^2 + 1))^2 ≠ (94 * (6 * (10657 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock10753 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (10753 + i.val))^2 + 1))^2 ≠ (94 * (6 * (10753 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock10849 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (10849 + i.val))^2 + 1))^2 ≠ (94 * (6 * (10849 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock10945 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (10945 + i.val))^2 + 1))^2 ≠ (94 * (6 * (10945 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock11041 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (11041 + i.val))^2 + 1))^2 ≠ (94 * (6 * (11041 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock11137 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (11137 + i.val))^2 + 1))^2 ≠ (94 * (6 * (11137 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock11233 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (11233 + i.val))^2 + 1))^2 ≠ (94 * (6 * (11233 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock11329 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (11329 + i.val))^2 + 1))^2 ≠ (94 * (6 * (11329 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock11425 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (11425 + i.val))^2 + 1))^2 ≠ (94 * (6 * (11425 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock11521 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (11521 + i.val))^2 + 1))^2 ≠ (94 * (6 * (11521 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock11617 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (11617 + i.val))^2 + 1))^2 ≠ (94 * (6 * (11617 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock11713 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (11713 + i.val))^2 + 1))^2 ≠ (94 * (6 * (11713 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock11809 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (11809 + i.val))^2 + 1))^2 ≠ (94 * (6 * (11809 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock11905 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (11905 + i.val))^2 + 1))^2 ≠ (94 * (6 * (11905 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock12001 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (12001 + i.val))^2 + 1))^2 ≠ (94 * (6 * (12001 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock12097 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (12097 + i.val))^2 + 1))^2 ≠ (94 * (6 * (12097 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock12193 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (12193 + i.val))^2 + 1))^2 ≠ (94 * (6 * (12193 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock12289 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (12289 + i.val))^2 + 1))^2 ≠ (94 * (6 * (12289 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock12385 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (12385 + i.val))^2 + 1))^2 ≠ (94 * (6 * (12385 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock12481 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (12481 + i.val))^2 + 1))^2 ≠ (94 * (6 * (12481 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock12577 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (12577 + i.val))^2 + 1))^2 ≠ (94 * (6 * (12577 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock12673 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (12673 + i.val))^2 + 1))^2 ≠ (94 * (6 * (12673 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock12769 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (12769 + i.val))^2 + 1))^2 ≠ (94 * (6 * (12769 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock12865 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (12865 + i.val))^2 + 1))^2 ≠ (94 * (6 * (12865 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock12961 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (12961 + i.val))^2 + 1))^2 ≠ (94 * (6 * (12961 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock13057 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (13057 + i.val))^2 + 1))^2 ≠ (94 * (6 * (13057 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock13153 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (13153 + i.val))^2 + 1))^2 ≠ (94 * (6 * (13153 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock13249 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (13249 + i.val))^2 + 1))^2 ≠ (94 * (6 * (13249 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock13345 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (13345 + i.val))^2 + 1))^2 ≠ (94 * (6 * (13345 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock13441 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (13441 + i.val))^2 + 1))^2 ≠ (94 * (6 * (13441 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock13537 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (13537 + i.val))^2 + 1))^2 ≠ (94 * (6 * (13537 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock13633 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (13633 + i.val))^2 + 1))^2 ≠ (94 * (6 * (13633 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock13729 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (13729 + i.val))^2 + 1))^2 ≠ (94 * (6 * (13729 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock13825 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (13825 + i.val))^2 + 1))^2 ≠ (94 * (6 * (13825 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock13921 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (13921 + i.val))^2 + 1))^2 ≠ (94 * (6 * (13921 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock14017 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (14017 + i.val))^2 + 1))^2 ≠ (94 * (6 * (14017 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock14113 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (14113 + i.val))^2 + 1))^2 ≠ (94 * (6 * (14113 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock14209 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (14209 + i.val))^2 + 1))^2 ≠ (94 * (6 * (14209 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock14305 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (14305 + i.val))^2 + 1))^2 ≠ (94 * (6 * (14305 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock14401 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (14401 + i.val))^2 + 1))^2 ≠ (94 * (6 * (14401 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock14497 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (14497 + i.val))^2 + 1))^2 ≠ (94 * (6 * (14497 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock14593 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (14593 + i.val))^2 + 1))^2 ≠ (94 * (6 * (14593 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock14689 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (14689 + i.val))^2 + 1))^2 ≠ (94 * (6 * (14689 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock14785 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (14785 + i.val))^2 + 1))^2 ≠ (94 * (6 * (14785 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock14881 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (14881 + i.val))^2 + 1))^2 ≠ (94 * (6 * (14881 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock14977 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (14977 + i.val))^2 + 1))^2 ≠ (94 * (6 * (14977 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock15073 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (15073 + i.val))^2 + 1))^2 ≠ (94 * (6 * (15073 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock15169 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (15169 + i.val))^2 + 1))^2 ≠ (94 * (6 * (15169 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock15265 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (15265 + i.val))^2 + 1))^2 ≠ (94 * (6 * (15265 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock15361 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (15361 + i.val))^2 + 1))^2 ≠ (94 * (6 * (15361 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock15457 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (15457 + i.val))^2 + 1))^2 ≠ (94 * (6 * (15457 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock15553 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (15553 + i.val))^2 + 1))^2 ≠ (94 * (6 * (15553 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock15649 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (15649 + i.val))^2 + 1))^2 ≠ (94 * (6 * (15649 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock15745 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (15745 + i.val))^2 + 1))^2 ≠ (94 * (6 * (15745 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock15841 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (15841 + i.val))^2 + 1))^2 ≠ (94 * (6 * (15841 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock15937 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (15937 + i.val))^2 + 1))^2 ≠ (94 * (6 * (15937 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock16033 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (16033 + i.val))^2 + 1))^2 ≠ (94 * (6 * (16033 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock16129 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (16129 + i.val))^2 + 1))^2 ≠ (94 * (6 * (16129 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock16225 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (16225 + i.val))^2 + 1))^2 ≠ (94 * (6 * (16225 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock16321 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (16321 + i.val))^2 + 1))^2 ≠ (94 * (6 * (16321 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock16417 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (16417 + i.val))^2 + 1))^2 ≠ (94 * (6 * (16417 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock16513 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (16513 + i.val))^2 + 1))^2 ≠ (94 * (6 * (16513 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock16609 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (16609 + i.val))^2 + 1))^2 ≠ (94 * (6 * (16609 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock16705 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (16705 + i.val))^2 + 1))^2 ≠ (94 * (6 * (16705 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock16801 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (16801 + i.val))^2 + 1))^2 ≠ (94 * (6 * (16801 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock16897 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (16897 + i.val))^2 + 1))^2 ≠ (94 * (6 * (16897 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock16993 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (16993 + i.val))^2 + 1))^2 ≠ (94 * (6 * (16993 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock17089 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (17089 + i.val))^2 + 1))^2 ≠ (94 * (6 * (17089 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock17185 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (17185 + i.val))^2 + 1))^2 ≠ (94 * (6 * (17185 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock17281 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (17281 + i.val))^2 + 1))^2 ≠ (94 * (6 * (17281 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock17377 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (17377 + i.val))^2 + 1))^2 ≠ (94 * (6 * (17377 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock17473 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (17473 + i.val))^2 + 1))^2 ≠ (94 * (6 * (17473 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock17569 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (17569 + i.val))^2 + 1))^2 ≠ (94 * (6 * (17569 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock17665 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (17665 + i.val))^2 + 1))^2 ≠ (94 * (6 * (17665 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock17761 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (17761 + i.val))^2 + 1))^2 ≠ (94 * (6 * (17761 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock17857 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (17857 + i.val))^2 + 1))^2 ≠ (94 * (6 * (17857 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock17953 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (17953 + i.val))^2 + 1))^2 ≠ (94 * (6 * (17953 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock18049 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (18049 + i.val))^2 + 1))^2 ≠ (94 * (6 * (18049 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock18145 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (18145 + i.val))^2 + 1))^2 ≠ (94 * (6 * (18145 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock18241 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (18241 + i.val))^2 + 1))^2 ≠ (94 * (6 * (18241 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock18337 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (18337 + i.val))^2 + 1))^2 ≠ (94 * (6 * (18337 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock18433 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (18433 + i.val))^2 + 1))^2 ≠ (94 * (6 * (18433 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock18529 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (18529 + i.val))^2 + 1))^2 ≠ (94 * (6 * (18529 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock18625 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (18625 + i.val))^2 + 1))^2 ≠ (94 * (6 * (18625 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock18721 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (18721 + i.val))^2 + 1))^2 ≠ (94 * (6 * (18721 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock18817 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (18817 + i.val))^2 + 1))^2 ≠ (94 * (6 * (18817 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock18913 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (18913 + i.val))^2 + 1))^2 ≠ (94 * (6 * (18913 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock19009 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (19009 + i.val))^2 + 1))^2 ≠ (94 * (6 * (19009 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock19105 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (19105 + i.val))^2 + 1))^2 ≠ (94 * (6 * (19105 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock19201 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (19201 + i.val))^2 + 1))^2 ≠ (94 * (6 * (19201 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock19297 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (19297 + i.val))^2 + 1))^2 ≠ (94 * (6 * (19297 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock19393 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (19393 + i.val))^2 + 1))^2 ≠ (94 * (6 * (19393 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock19489 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (19489 + i.val))^2 + 1))^2 ≠ (94 * (6 * (19489 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock19585 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (19585 + i.val))^2 + 1))^2 ≠ (94 * (6 * (19585 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock19681 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (19681 + i.val))^2 + 1))^2 ≠ (94 * (6 * (19681 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock19777 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (19777 + i.val))^2 + 1))^2 ≠ (94 * (6 * (19777 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock19873 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (19873 + i.val))^2 + 1))^2 ≠ (94 * (6 * (19873 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock19969 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (19969 + i.val))^2 + 1))^2 ≠ (94 * (6 * (19969 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock20065 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (20065 + i.val))^2 + 1))^2 ≠ (94 * (6 * (20065 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock20161 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (20161 + i.val))^2 + 1))^2 ≠ (94 * (6 * (20161 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock20257 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (20257 + i.val))^2 + 1))^2 ≠ (94 * (6 * (20257 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock20353 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (20353 + i.val))^2 + 1))^2 ≠ (94 * (6 * (20353 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock20449 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (20449 + i.val))^2 + 1))^2 ≠ (94 * (6 * (20449 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock20545 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (20545 + i.val))^2 + 1))^2 ≠ (94 * (6 * (20545 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock20641 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (20641 + i.val))^2 + 1))^2 ≠ (94 * (6 * (20641 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock20737 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (20737 + i.val))^2 + 1))^2 ≠ (94 * (6 * (20737 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock20833 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (20833 + i.val))^2 + 1))^2 ≠ (94 * (6 * (20833 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock20929 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (20929 + i.val))^2 + 1))^2 ≠ (94 * (6 * (20929 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock21025 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (21025 + i.val))^2 + 1))^2 ≠ (94 * (6 * (21025 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock21121 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (21121 + i.val))^2 + 1))^2 ≠ (94 * (6 * (21121 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock21217 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (21217 + i.val))^2 + 1))^2 ≠ (94 * (6 * (21217 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock21313 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (21313 + i.val))^2 + 1))^2 ≠ (94 * (6 * (21313 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock21409 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (21409 + i.val))^2 + 1))^2 ≠ (94 * (6 * (21409 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock21505 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (21505 + i.val))^2 + 1))^2 ≠ (94 * (6 * (21505 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock21601 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (21601 + i.val))^2 + 1))^2 ≠ (94 * (6 * (21601 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock21697 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (21697 + i.val))^2 + 1))^2 ≠ (94 * (6 * (21697 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock21793 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (21793 + i.val))^2 + 1))^2 ≠ (94 * (6 * (21793 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock21889 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (21889 + i.val))^2 + 1))^2 ≠ (94 * (6 * (21889 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock21985 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (21985 + i.val))^2 + 1))^2 ≠ (94 * (6 * (21985 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock22081 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (22081 + i.val))^2 + 1))^2 ≠ (94 * (6 * (22081 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock22177 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (22177 + i.val))^2 + 1))^2 ≠ (94 * (6 * (22177 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock22273 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (22273 + i.val))^2 + 1))^2 ≠ (94 * (6 * (22273 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock22369 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (22369 + i.val))^2 + 1))^2 ≠ (94 * (6 * (22369 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock22465 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (22465 + i.val))^2 + 1))^2 ≠ (94 * (6 * (22465 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock22561 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (22561 + i.val))^2 + 1))^2 ≠ (94 * (6 * (22561 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock22657 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (22657 + i.val))^2 + 1))^2 ≠ (94 * (6 * (22657 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock22753 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (22753 + i.val))^2 + 1))^2 ≠ (94 * (6 * (22753 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock22849 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (22849 + i.val))^2 + 1))^2 ≠ (94 * (6 * (22849 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock22945 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (22945 + i.val))^2 + 1))^2 ≠ (94 * (6 * (22945 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock23041 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (23041 + i.val))^2 + 1))^2 ≠ (94 * (6 * (23041 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock23137 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (23137 + i.val))^2 + 1))^2 ≠ (94 * (6 * (23137 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock23233 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (23233 + i.val))^2 + 1))^2 ≠ (94 * (6 * (23233 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock23329 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (23329 + i.val))^2 + 1))^2 ≠ (94 * (6 * (23329 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock23425 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (23425 + i.val))^2 + 1))^2 ≠ (94 * (6 * (23425 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock23521 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (23521 + i.val))^2 + 1))^2 ≠ (94 * (6 * (23521 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock23617 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (23617 + i.val))^2 + 1))^2 ≠ (94 * (6 * (23617 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock23713 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (23713 + i.val))^2 + 1))^2 ≠ (94 * (6 * (23713 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock23809 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (23809 + i.val))^2 + 1))^2 ≠ (94 * (6 * (23809 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock23905 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (23905 + i.val))^2 + 1))^2 ≠ (94 * (6 * (23905 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock24001 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (24001 + i.val))^2 + 1))^2 ≠ (94 * (6 * (24001 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock24097 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (24097 + i.val))^2 + 1))^2 ≠ (94 * (6 * (24097 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock24193 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (24193 + i.val))^2 + 1))^2 ≠ (94 * (6 * (24193 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock24289 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (24289 + i.val))^2 + 1))^2 ≠ (94 * (6 * (24289 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock24385 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (24385 + i.val))^2 + 1))^2 ≠ (94 * (6 * (24385 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock24481 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (24481 + i.val))^2 + 1))^2 ≠ (94 * (6 * (24481 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock24577 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (24577 + i.val))^2 + 1))^2 ≠ (94 * (6 * (24577 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock24673 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (24673 + i.val))^2 + 1))^2 ≠ (94 * (6 * (24673 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock24769 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (24769 + i.val))^2 + 1))^2 ≠ (94 * (6 * (24769 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock24865 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (24865 + i.val))^2 + 1))^2 ≠ (94 * (6 * (24865 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock24961 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (24961 + i.val))^2 + 1))^2 ≠ (94 * (6 * (24961 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock25057 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (25057 + i.val))^2 + 1))^2 ≠ (94 * (6 * (25057 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock25153 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (25153 + i.val))^2 + 1))^2 ≠ (94 * (6 * (25153 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock25249 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (25249 + i.val))^2 + 1))^2 ≠ (94 * (6 * (25249 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock25345 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (25345 + i.val))^2 + 1))^2 ≠ (94 * (6 * (25345 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock25441 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (25441 + i.val))^2 + 1))^2 ≠ (94 * (6 * (25441 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock25537 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (25537 + i.val))^2 + 1))^2 ≠ (94 * (6 * (25537 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock25633 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (25633 + i.val))^2 + 1))^2 ≠ (94 * (6 * (25633 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock25729 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (25729 + i.val))^2 + 1))^2 ≠ (94 * (6 * (25729 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock25825 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (25825 + i.val))^2 + 1))^2 ≠ (94 * (6 * (25825 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock25921 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (25921 + i.val))^2 + 1))^2 ≠ (94 * (6 * (25921 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock26017 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (26017 + i.val))^2 + 1))^2 ≠ (94 * (6 * (26017 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock26113 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (26113 + i.val))^2 + 1))^2 ≠ (94 * (6 * (26113 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock26209 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (26209 + i.val))^2 + 1))^2 ≠ (94 * (6 * (26209 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock26305 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (26305 + i.val))^2 + 1))^2 ≠ (94 * (6 * (26305 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock26401 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (26401 + i.val))^2 + 1))^2 ≠ (94 * (6 * (26401 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock26497 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (26497 + i.val))^2 + 1))^2 ≠ (94 * (6 * (26497 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock26593 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (26593 + i.val))^2 + 1))^2 ≠ (94 * (6 * (26593 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock26689 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (26689 + i.val))^2 + 1))^2 ≠ (94 * (6 * (26689 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock26785 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (26785 + i.val))^2 + 1))^2 ≠ (94 * (6 * (26785 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock26881 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (26881 + i.val))^2 + 1))^2 ≠ (94 * (6 * (26881 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock26977 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (26977 + i.val))^2 + 1))^2 ≠ (94 * (6 * (26977 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock27073 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (27073 + i.val))^2 + 1))^2 ≠ (94 * (6 * (27073 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock27169 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (27169 + i.val))^2 + 1))^2 ≠ (94 * (6 * (27169 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock27265 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (27265 + i.val))^2 + 1))^2 ≠ (94 * (6 * (27265 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock27361 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (27361 + i.val))^2 + 1))^2 ≠ (94 * (6 * (27361 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock27457 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (27457 + i.val))^2 + 1))^2 ≠ (94 * (6 * (27457 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock27553 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (27553 + i.val))^2 + 1))^2 ≠ (94 * (6 * (27553 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock27649 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (27649 + i.val))^2 + 1))^2 ≠ (94 * (6 * (27649 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock27745 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (27745 + i.val))^2 + 1))^2 ≠ (94 * (6 * (27745 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock27841 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (27841 + i.val))^2 + 1))^2 ≠ (94 * (6 * (27841 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock27937 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (27937 + i.val))^2 + 1))^2 ≠ (94 * (6 * (27937 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock28033 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (28033 + i.val))^2 + 1))^2 ≠ (94 * (6 * (28033 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock28129 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (28129 + i.val))^2 + 1))^2 ≠ (94 * (6 * (28129 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock28225 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (28225 + i.val))^2 + 1))^2 ≠ (94 * (6 * (28225 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock28321 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (28321 + i.val))^2 + 1))^2 ≠ (94 * (6 * (28321 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock28417 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (28417 + i.val))^2 + 1))^2 ≠ (94 * (6 * (28417 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock28513 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (28513 + i.val))^2 + 1))^2 ≠ (94 * (6 * (28513 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock28609 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (28609 + i.val))^2 + 1))^2 ≠ (94 * (6 * (28609 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock28705 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (28705 + i.val))^2 + 1))^2 ≠ (94 * (6 * (28705 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock28801 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (28801 + i.val))^2 + 1))^2 ≠ (94 * (6 * (28801 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock28897 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (28897 + i.val))^2 + 1))^2 ≠ (94 * (6 * (28897 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock28993 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (28993 + i.val))^2 + 1))^2 ≠ (94 * (6 * (28993 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock29089 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (29089 + i.val))^2 + 1))^2 ≠ (94 * (6 * (29089 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock29185 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (29185 + i.val))^2 + 1))^2 ≠ (94 * (6 * (29185 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock29281 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (29281 + i.val))^2 + 1))^2 ≠ (94 * (6 * (29281 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock29377 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (29377 + i.val))^2 + 1))^2 ≠ (94 * (6 * (29377 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock29473 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (29473 + i.val))^2 + 1))^2 ≠ (94 * (6 * (29473 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock29569 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (29569 + i.val))^2 + 1))^2 ≠ (94 * (6 * (29569 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock29665 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (29665 + i.val))^2 + 1))^2 ≠ (94 * (6 * (29665 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock29761 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (29761 + i.val))^2 + 1))^2 ≠ (94 * (6 * (29761 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock29857 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (29857 + i.val))^2 + 1))^2 ≠ (94 * (6 * (29857 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock29953 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (29953 + i.val))^2 + 1))^2 ≠ (94 * (6 * (29953 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock30049 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (30049 + i.val))^2 + 1))^2 ≠ (94 * (6 * (30049 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock30145 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (30145 + i.val))^2 + 1))^2 ≠ (94 * (6 * (30145 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock30241 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (30241 + i.val))^2 + 1))^2 ≠ (94 * (6 * (30241 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock30337 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (30337 + i.val))^2 + 1))^2 ≠ (94 * (6 * (30337 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock30433 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (30433 + i.val))^2 + 1))^2 ≠ (94 * (6 * (30433 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock30529 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (30529 + i.val))^2 + 1))^2 ≠ (94 * (6 * (30529 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock30625 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (30625 + i.val))^2 + 1))^2 ≠ (94 * (6 * (30625 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock30721 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (30721 + i.val))^2 + 1))^2 ≠ (94 * (6 * (30721 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock30817 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (30817 + i.val))^2 + 1))^2 ≠ (94 * (6 * (30817 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock30913 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (30913 + i.val))^2 + 1))^2 ≠ (94 * (6 * (30913 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock31009 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (31009 + i.val))^2 + 1))^2 ≠ (94 * (6 * (31009 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock31105 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (31105 + i.val))^2 + 1))^2 ≠ (94 * (6 * (31105 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock31201 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (31201 + i.val))^2 + 1))^2 ≠ (94 * (6 * (31201 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock31297 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (31297 + i.val))^2 + 1))^2 ≠ (94 * (6 * (31297 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock31393 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (31393 + i.val))^2 + 1))^2 ≠ (94 * (6 * (31393 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock31489 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (31489 + i.val))^2 + 1))^2 ≠ (94 * (6 * (31489 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock31585 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (31585 + i.val))^2 + 1))^2 ≠ (94 * (6 * (31585 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock31681 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (31681 + i.val))^2 + 1))^2 ≠ (94 * (6 * (31681 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock31777 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (31777 + i.val))^2 + 1))^2 ≠ (94 * (6 * (31777 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock31873 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (31873 + i.val))^2 + 1))^2 ≠ (94 * (6 * (31873 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock31969 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (31969 + i.val))^2 + 1))^2 ≠ (94 * (6 * (31969 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock32065 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (32065 + i.val))^2 + 1))^2 ≠ (94 * (6 * (32065 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock32161 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (32161 + i.val))^2 + 1))^2 ≠ (94 * (6 * (32161 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock32257 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (32257 + i.val))^2 + 1))^2 ≠ (94 * (6 * (32257 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock32353 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (32353 + i.val))^2 + 1))^2 ≠ (94 * (6 * (32353 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock32449 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (32449 + i.val))^2 + 1))^2 ≠ (94 * (6 * (32449 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock32545 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (32545 + i.val))^2 + 1))^2 ≠ (94 * (6 * (32545 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock32641 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (32641 + i.val))^2 + 1))^2 ≠ (94 * (6 * (32641 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock32737 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (32737 + i.val))^2 + 1))^2 ≠ (94 * (6 * (32737 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock32833 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (32833 + i.val))^2 + 1))^2 ≠ (94 * (6 * (32833 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock32929 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (32929 + i.val))^2 + 1))^2 ≠ (94 * (6 * (32929 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock33025 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (33025 + i.val))^2 + 1))^2 ≠ (94 * (6 * (33025 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock33121 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (33121 + i.val))^2 + 1))^2 ≠ (94 * (6 * (33121 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock33217 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (33217 + i.val))^2 + 1))^2 ≠ (94 * (6 * (33217 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock33313 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (33313 + i.val))^2 + 1))^2 ≠ (94 * (6 * (33313 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock33409 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (33409 + i.val))^2 + 1))^2 ≠ (94 * (6 * (33409 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock33505 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (33505 + i.val))^2 + 1))^2 ≠ (94 * (6 * (33505 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock33601 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (33601 + i.val))^2 + 1))^2 ≠ (94 * (6 * (33601 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock33697 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (33697 + i.val))^2 + 1))^2 ≠ (94 * (6 * (33697 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock33793 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (33793 + i.val))^2 + 1))^2 ≠ (94 * (6 * (33793 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock33889 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (33889 + i.val))^2 + 1))^2 ≠ (94 * (6 * (33889 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock33985 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (33985 + i.val))^2 + 1))^2 ≠ (94 * (6 * (33985 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock34081 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (34081 + i.val))^2 + 1))^2 ≠ (94 * (6 * (34081 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock34177 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (34177 + i.val))^2 + 1))^2 ≠ (94 * (6 * (34177 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock34273 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (34273 + i.val))^2 + 1))^2 ≠ (94 * (6 * (34273 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock34369 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (34369 + i.val))^2 + 1))^2 ≠ (94 * (6 * (34369 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock34465 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (34465 + i.val))^2 + 1))^2 ≠ (94 * (6 * (34465 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock34561 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (34561 + i.val))^2 + 1))^2 ≠ (94 * (6 * (34561 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock34657 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (34657 + i.val))^2 + 1))^2 ≠ (94 * (6 * (34657 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock34753 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (34753 + i.val))^2 + 1))^2 ≠ (94 * (6 * (34753 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock34849 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (34849 + i.val))^2 + 1))^2 ≠ (94 * (6 * (34849 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock34945 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (34945 + i.val))^2 + 1))^2 ≠ (94 * (6 * (34945 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock35041 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (35041 + i.val))^2 + 1))^2 ≠ (94 * (6 * (35041 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock35137 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (35137 + i.val))^2 + 1))^2 ≠ (94 * (6 * (35137 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock35233 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (35233 + i.val))^2 + 1))^2 ≠ (94 * (6 * (35233 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock35329 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (35329 + i.val))^2 + 1))^2 ≠ (94 * (6 * (35329 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock35425 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (35425 + i.val))^2 + 1))^2 ≠ (94 * (6 * (35425 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock35521 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (35521 + i.val))^2 + 1))^2 ≠ (94 * (6 * (35521 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock35617 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (35617 + i.val))^2 + 1))^2 ≠ (94 * (6 * (35617 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock35713 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (35713 + i.val))^2 + 1))^2 ≠ (94 * (6 * (35713 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock35809 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (35809 + i.val))^2 + 1))^2 ≠ (94 * (6 * (35809 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock35905 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (35905 + i.val))^2 + 1))^2 ≠ (94 * (6 * (35905 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock36001 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (36001 + i.val))^2 + 1))^2 ≠ (94 * (6 * (36001 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock36097 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (36097 + i.val))^2 + 1))^2 ≠ (94 * (6 * (36097 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock36193 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (36193 + i.val))^2 + 1))^2 ≠ (94 * (6 * (36193 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock36289 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (36289 + i.val))^2 + 1))^2 ≠ (94 * (6 * (36289 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock36385 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (36385 + i.val))^2 + 1))^2 ≠ (94 * (6 * (36385 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock36481 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (36481 + i.val))^2 + 1))^2 ≠ (94 * (6 * (36481 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock36577 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (36577 + i.val))^2 + 1))^2 ≠ (94 * (6 * (36577 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock36673 : ∀ i : Fin 96,
    (Nat.sqrt (94 * (6 * (36673 + i.val))^2 + 1))^2 ≠ (94 * (6 * (36673 + i.val))^2 + 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock36769 : ∀ i : Fin 75,
    (Nat.sqrt (94 * (6 * (36769 + i.val))^2 + 1))^2 ≠ (94 * (6 * (36769 + i.val))^2 + 1) := by
  decide +kernel

private theorem checkChunk1 (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 960) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 96
  · skip
    have he : 1 + (k - 1) = k := by omega
    have hh := checkedBlock1 ⟨k-1, by omega⟩
    change (Nat.sqrt (94 * (6 * (1 + (k-1)))^2 + 1))^2 ≠ (94 * (6 * (1 + (k-1)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 192
  · skip
    have he : 97 + (k - 97) = k := by omega
    have hh := checkedBlock97 ⟨k-97, by omega⟩
    change (Nat.sqrt (94 * (6 * (97 + (k-97)))^2 + 1))^2 ≠ (94 * (6 * (97 + (k-97)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 288
  · skip
    have he : 193 + (k - 193) = k := by omega
    have hh := checkedBlock193 ⟨k-193, by omega⟩
    change (Nat.sqrt (94 * (6 * (193 + (k-193)))^2 + 1))^2 ≠ (94 * (6 * (193 + (k-193)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 384
  · skip
    have he : 289 + (k - 289) = k := by omega
    have hh := checkedBlock289 ⟨k-289, by omega⟩
    change (Nat.sqrt (94 * (6 * (289 + (k-289)))^2 + 1))^2 ≠ (94 * (6 * (289 + (k-289)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 480
  · skip
    have he : 385 + (k - 385) = k := by omega
    have hh := checkedBlock385 ⟨k-385, by omega⟩
    change (Nat.sqrt (94 * (6 * (385 + (k-385)))^2 + 1))^2 ≠ (94 * (6 * (385 + (k-385)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 576
  · skip
    have he : 481 + (k - 481) = k := by omega
    have hh := checkedBlock481 ⟨k-481, by omega⟩
    change (Nat.sqrt (94 * (6 * (481 + (k-481)))^2 + 1))^2 ≠ (94 * (6 * (481 + (k-481)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 672
  · skip
    have he : 577 + (k - 577) = k := by omega
    have hh := checkedBlock577 ⟨k-577, by omega⟩
    change (Nat.sqrt (94 * (6 * (577 + (k-577)))^2 + 1))^2 ≠ (94 * (6 * (577 + (k-577)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 768
  · skip
    have he : 673 + (k - 673) = k := by omega
    have hh := checkedBlock673 ⟨k-673, by omega⟩
    change (Nat.sqrt (94 * (6 * (673 + (k-673)))^2 + 1))^2 ≠ (94 * (6 * (673 + (k-673)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 864
  · skip
    have he : 769 + (k - 769) = k := by omega
    have hh := checkedBlock769 ⟨k-769, by omega⟩
    change (Nat.sqrt (94 * (6 * (769 + (k-769)))^2 + 1))^2 ≠ (94 * (6 * (769 + (k-769)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 865 + (k - 865) = k := by omega
  have hh := checkedBlock865 ⟨k-865, by omega⟩
  change (Nat.sqrt (94 * (6 * (865 + (k-865)))^2 + 1))^2 ≠ (94 * (6 * (865 + (k-865)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk961 (k : ℕ) (hl : 961 ≤ k) (hu : k ≤ 1920) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 1056
  · skip
    have he : 961 + (k - 961) = k := by omega
    have hh := checkedBlock961 ⟨k-961, by omega⟩
    change (Nat.sqrt (94 * (6 * (961 + (k-961)))^2 + 1))^2 ≠ (94 * (6 * (961 + (k-961)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 1152
  · skip
    have he : 1057 + (k - 1057) = k := by omega
    have hh := checkedBlock1057 ⟨k-1057, by omega⟩
    change (Nat.sqrt (94 * (6 * (1057 + (k-1057)))^2 + 1))^2 ≠ (94 * (6 * (1057 + (k-1057)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 1248
  · skip
    have he : 1153 + (k - 1153) = k := by omega
    have hh := checkedBlock1153 ⟨k-1153, by omega⟩
    change (Nat.sqrt (94 * (6 * (1153 + (k-1153)))^2 + 1))^2 ≠ (94 * (6 * (1153 + (k-1153)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 1344
  · skip
    have he : 1249 + (k - 1249) = k := by omega
    have hh := checkedBlock1249 ⟨k-1249, by omega⟩
    change (Nat.sqrt (94 * (6 * (1249 + (k-1249)))^2 + 1))^2 ≠ (94 * (6 * (1249 + (k-1249)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 1440
  · skip
    have he : 1345 + (k - 1345) = k := by omega
    have hh := checkedBlock1345 ⟨k-1345, by omega⟩
    change (Nat.sqrt (94 * (6 * (1345 + (k-1345)))^2 + 1))^2 ≠ (94 * (6 * (1345 + (k-1345)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 1536
  · skip
    have he : 1441 + (k - 1441) = k := by omega
    have hh := checkedBlock1441 ⟨k-1441, by omega⟩
    change (Nat.sqrt (94 * (6 * (1441 + (k-1441)))^2 + 1))^2 ≠ (94 * (6 * (1441 + (k-1441)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 1632
  · skip
    have he : 1537 + (k - 1537) = k := by omega
    have hh := checkedBlock1537 ⟨k-1537, by omega⟩
    change (Nat.sqrt (94 * (6 * (1537 + (k-1537)))^2 + 1))^2 ≠ (94 * (6 * (1537 + (k-1537)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 1728
  · skip
    have he : 1633 + (k - 1633) = k := by omega
    have hh := checkedBlock1633 ⟨k-1633, by omega⟩
    change (Nat.sqrt (94 * (6 * (1633 + (k-1633)))^2 + 1))^2 ≠ (94 * (6 * (1633 + (k-1633)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 1824
  · skip
    have he : 1729 + (k - 1729) = k := by omega
    have hh := checkedBlock1729 ⟨k-1729, by omega⟩
    change (Nat.sqrt (94 * (6 * (1729 + (k-1729)))^2 + 1))^2 ≠ (94 * (6 * (1729 + (k-1729)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 1825 + (k - 1825) = k := by omega
  have hh := checkedBlock1825 ⟨k-1825, by omega⟩
  change (Nat.sqrt (94 * (6 * (1825 + (k-1825)))^2 + 1))^2 ≠ (94 * (6 * (1825 + (k-1825)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk1921 (k : ℕ) (hl : 1921 ≤ k) (hu : k ≤ 2880) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 2016
  · skip
    have he : 1921 + (k - 1921) = k := by omega
    have hh := checkedBlock1921 ⟨k-1921, by omega⟩
    change (Nat.sqrt (94 * (6 * (1921 + (k-1921)))^2 + 1))^2 ≠ (94 * (6 * (1921 + (k-1921)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 2112
  · skip
    have he : 2017 + (k - 2017) = k := by omega
    have hh := checkedBlock2017 ⟨k-2017, by omega⟩
    change (Nat.sqrt (94 * (6 * (2017 + (k-2017)))^2 + 1))^2 ≠ (94 * (6 * (2017 + (k-2017)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 2208
  · skip
    have he : 2113 + (k - 2113) = k := by omega
    have hh := checkedBlock2113 ⟨k-2113, by omega⟩
    change (Nat.sqrt (94 * (6 * (2113 + (k-2113)))^2 + 1))^2 ≠ (94 * (6 * (2113 + (k-2113)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 2304
  · skip
    have he : 2209 + (k - 2209) = k := by omega
    have hh := checkedBlock2209 ⟨k-2209, by omega⟩
    change (Nat.sqrt (94 * (6 * (2209 + (k-2209)))^2 + 1))^2 ≠ (94 * (6 * (2209 + (k-2209)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 2400
  · skip
    have he : 2305 + (k - 2305) = k := by omega
    have hh := checkedBlock2305 ⟨k-2305, by omega⟩
    change (Nat.sqrt (94 * (6 * (2305 + (k-2305)))^2 + 1))^2 ≠ (94 * (6 * (2305 + (k-2305)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 2496
  · skip
    have he : 2401 + (k - 2401) = k := by omega
    have hh := checkedBlock2401 ⟨k-2401, by omega⟩
    change (Nat.sqrt (94 * (6 * (2401 + (k-2401)))^2 + 1))^2 ≠ (94 * (6 * (2401 + (k-2401)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 2592
  · skip
    have he : 2497 + (k - 2497) = k := by omega
    have hh := checkedBlock2497 ⟨k-2497, by omega⟩
    change (Nat.sqrt (94 * (6 * (2497 + (k-2497)))^2 + 1))^2 ≠ (94 * (6 * (2497 + (k-2497)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 2688
  · skip
    have he : 2593 + (k - 2593) = k := by omega
    have hh := checkedBlock2593 ⟨k-2593, by omega⟩
    change (Nat.sqrt (94 * (6 * (2593 + (k-2593)))^2 + 1))^2 ≠ (94 * (6 * (2593 + (k-2593)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 2784
  · skip
    have he : 2689 + (k - 2689) = k := by omega
    have hh := checkedBlock2689 ⟨k-2689, by omega⟩
    change (Nat.sqrt (94 * (6 * (2689 + (k-2689)))^2 + 1))^2 ≠ (94 * (6 * (2689 + (k-2689)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 2785 + (k - 2785) = k := by omega
  have hh := checkedBlock2785 ⟨k-2785, by omega⟩
  change (Nat.sqrt (94 * (6 * (2785 + (k-2785)))^2 + 1))^2 ≠ (94 * (6 * (2785 + (k-2785)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk2881 (k : ℕ) (hl : 2881 ≤ k) (hu : k ≤ 3840) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 2976
  · skip
    have he : 2881 + (k - 2881) = k := by omega
    have hh := checkedBlock2881 ⟨k-2881, by omega⟩
    change (Nat.sqrt (94 * (6 * (2881 + (k-2881)))^2 + 1))^2 ≠ (94 * (6 * (2881 + (k-2881)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 3072
  · skip
    have he : 2977 + (k - 2977) = k := by omega
    have hh := checkedBlock2977 ⟨k-2977, by omega⟩
    change (Nat.sqrt (94 * (6 * (2977 + (k-2977)))^2 + 1))^2 ≠ (94 * (6 * (2977 + (k-2977)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 3168
  · skip
    have he : 3073 + (k - 3073) = k := by omega
    have hh := checkedBlock3073 ⟨k-3073, by omega⟩
    change (Nat.sqrt (94 * (6 * (3073 + (k-3073)))^2 + 1))^2 ≠ (94 * (6 * (3073 + (k-3073)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 3264
  · skip
    have he : 3169 + (k - 3169) = k := by omega
    have hh := checkedBlock3169 ⟨k-3169, by omega⟩
    change (Nat.sqrt (94 * (6 * (3169 + (k-3169)))^2 + 1))^2 ≠ (94 * (6 * (3169 + (k-3169)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 3360
  · skip
    have he : 3265 + (k - 3265) = k := by omega
    have hh := checkedBlock3265 ⟨k-3265, by omega⟩
    change (Nat.sqrt (94 * (6 * (3265 + (k-3265)))^2 + 1))^2 ≠ (94 * (6 * (3265 + (k-3265)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 3456
  · skip
    have he : 3361 + (k - 3361) = k := by omega
    have hh := checkedBlock3361 ⟨k-3361, by omega⟩
    change (Nat.sqrt (94 * (6 * (3361 + (k-3361)))^2 + 1))^2 ≠ (94 * (6 * (3361 + (k-3361)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 3552
  · skip
    have he : 3457 + (k - 3457) = k := by omega
    have hh := checkedBlock3457 ⟨k-3457, by omega⟩
    change (Nat.sqrt (94 * (6 * (3457 + (k-3457)))^2 + 1))^2 ≠ (94 * (6 * (3457 + (k-3457)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 3648
  · skip
    have he : 3553 + (k - 3553) = k := by omega
    have hh := checkedBlock3553 ⟨k-3553, by omega⟩
    change (Nat.sqrt (94 * (6 * (3553 + (k-3553)))^2 + 1))^2 ≠ (94 * (6 * (3553 + (k-3553)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 3744
  · skip
    have he : 3649 + (k - 3649) = k := by omega
    have hh := checkedBlock3649 ⟨k-3649, by omega⟩
    change (Nat.sqrt (94 * (6 * (3649 + (k-3649)))^2 + 1))^2 ≠ (94 * (6 * (3649 + (k-3649)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 3745 + (k - 3745) = k := by omega
  have hh := checkedBlock3745 ⟨k-3745, by omega⟩
  change (Nat.sqrt (94 * (6 * (3745 + (k-3745)))^2 + 1))^2 ≠ (94 * (6 * (3745 + (k-3745)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk3841 (k : ℕ) (hl : 3841 ≤ k) (hu : k ≤ 4800) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 3936
  · skip
    have he : 3841 + (k - 3841) = k := by omega
    have hh := checkedBlock3841 ⟨k-3841, by omega⟩
    change (Nat.sqrt (94 * (6 * (3841 + (k-3841)))^2 + 1))^2 ≠ (94 * (6 * (3841 + (k-3841)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 4032
  · skip
    have he : 3937 + (k - 3937) = k := by omega
    have hh := checkedBlock3937 ⟨k-3937, by omega⟩
    change (Nat.sqrt (94 * (6 * (3937 + (k-3937)))^2 + 1))^2 ≠ (94 * (6 * (3937 + (k-3937)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 4128
  · skip
    have he : 4033 + (k - 4033) = k := by omega
    have hh := checkedBlock4033 ⟨k-4033, by omega⟩
    change (Nat.sqrt (94 * (6 * (4033 + (k-4033)))^2 + 1))^2 ≠ (94 * (6 * (4033 + (k-4033)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 4224
  · skip
    have he : 4129 + (k - 4129) = k := by omega
    have hh := checkedBlock4129 ⟨k-4129, by omega⟩
    change (Nat.sqrt (94 * (6 * (4129 + (k-4129)))^2 + 1))^2 ≠ (94 * (6 * (4129 + (k-4129)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 4320
  · skip
    have he : 4225 + (k - 4225) = k := by omega
    have hh := checkedBlock4225 ⟨k-4225, by omega⟩
    change (Nat.sqrt (94 * (6 * (4225 + (k-4225)))^2 + 1))^2 ≠ (94 * (6 * (4225 + (k-4225)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 4416
  · skip
    have he : 4321 + (k - 4321) = k := by omega
    have hh := checkedBlock4321 ⟨k-4321, by omega⟩
    change (Nat.sqrt (94 * (6 * (4321 + (k-4321)))^2 + 1))^2 ≠ (94 * (6 * (4321 + (k-4321)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 4512
  · skip
    have he : 4417 + (k - 4417) = k := by omega
    have hh := checkedBlock4417 ⟨k-4417, by omega⟩
    change (Nat.sqrt (94 * (6 * (4417 + (k-4417)))^2 + 1))^2 ≠ (94 * (6 * (4417 + (k-4417)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 4608
  · skip
    have he : 4513 + (k - 4513) = k := by omega
    have hh := checkedBlock4513 ⟨k-4513, by omega⟩
    change (Nat.sqrt (94 * (6 * (4513 + (k-4513)))^2 + 1))^2 ≠ (94 * (6 * (4513 + (k-4513)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 4704
  · skip
    have he : 4609 + (k - 4609) = k := by omega
    have hh := checkedBlock4609 ⟨k-4609, by omega⟩
    change (Nat.sqrt (94 * (6 * (4609 + (k-4609)))^2 + 1))^2 ≠ (94 * (6 * (4609 + (k-4609)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 4705 + (k - 4705) = k := by omega
  have hh := checkedBlock4705 ⟨k-4705, by omega⟩
  change (Nat.sqrt (94 * (6 * (4705 + (k-4705)))^2 + 1))^2 ≠ (94 * (6 * (4705 + (k-4705)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk4801 (k : ℕ) (hl : 4801 ≤ k) (hu : k ≤ 5760) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 4896
  · skip
    have he : 4801 + (k - 4801) = k := by omega
    have hh := checkedBlock4801 ⟨k-4801, by omega⟩
    change (Nat.sqrt (94 * (6 * (4801 + (k-4801)))^2 + 1))^2 ≠ (94 * (6 * (4801 + (k-4801)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 4992
  · skip
    have he : 4897 + (k - 4897) = k := by omega
    have hh := checkedBlock4897 ⟨k-4897, by omega⟩
    change (Nat.sqrt (94 * (6 * (4897 + (k-4897)))^2 + 1))^2 ≠ (94 * (6 * (4897 + (k-4897)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 5088
  · skip
    have he : 4993 + (k - 4993) = k := by omega
    have hh := checkedBlock4993 ⟨k-4993, by omega⟩
    change (Nat.sqrt (94 * (6 * (4993 + (k-4993)))^2 + 1))^2 ≠ (94 * (6 * (4993 + (k-4993)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 5184
  · skip
    have he : 5089 + (k - 5089) = k := by omega
    have hh := checkedBlock5089 ⟨k-5089, by omega⟩
    change (Nat.sqrt (94 * (6 * (5089 + (k-5089)))^2 + 1))^2 ≠ (94 * (6 * (5089 + (k-5089)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 5280
  · skip
    have he : 5185 + (k - 5185) = k := by omega
    have hh := checkedBlock5185 ⟨k-5185, by omega⟩
    change (Nat.sqrt (94 * (6 * (5185 + (k-5185)))^2 + 1))^2 ≠ (94 * (6 * (5185 + (k-5185)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 5376
  · skip
    have he : 5281 + (k - 5281) = k := by omega
    have hh := checkedBlock5281 ⟨k-5281, by omega⟩
    change (Nat.sqrt (94 * (6 * (5281 + (k-5281)))^2 + 1))^2 ≠ (94 * (6 * (5281 + (k-5281)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 5472
  · skip
    have he : 5377 + (k - 5377) = k := by omega
    have hh := checkedBlock5377 ⟨k-5377, by omega⟩
    change (Nat.sqrt (94 * (6 * (5377 + (k-5377)))^2 + 1))^2 ≠ (94 * (6 * (5377 + (k-5377)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 5568
  · skip
    have he : 5473 + (k - 5473) = k := by omega
    have hh := checkedBlock5473 ⟨k-5473, by omega⟩
    change (Nat.sqrt (94 * (6 * (5473 + (k-5473)))^2 + 1))^2 ≠ (94 * (6 * (5473 + (k-5473)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 5664
  · skip
    have he : 5569 + (k - 5569) = k := by omega
    have hh := checkedBlock5569 ⟨k-5569, by omega⟩
    change (Nat.sqrt (94 * (6 * (5569 + (k-5569)))^2 + 1))^2 ≠ (94 * (6 * (5569 + (k-5569)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 5665 + (k - 5665) = k := by omega
  have hh := checkedBlock5665 ⟨k-5665, by omega⟩
  change (Nat.sqrt (94 * (6 * (5665 + (k-5665)))^2 + 1))^2 ≠ (94 * (6 * (5665 + (k-5665)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk5761 (k : ℕ) (hl : 5761 ≤ k) (hu : k ≤ 6720) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 5856
  · skip
    have he : 5761 + (k - 5761) = k := by omega
    have hh := checkedBlock5761 ⟨k-5761, by omega⟩
    change (Nat.sqrt (94 * (6 * (5761 + (k-5761)))^2 + 1))^2 ≠ (94 * (6 * (5761 + (k-5761)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 5952
  · skip
    have he : 5857 + (k - 5857) = k := by omega
    have hh := checkedBlock5857 ⟨k-5857, by omega⟩
    change (Nat.sqrt (94 * (6 * (5857 + (k-5857)))^2 + 1))^2 ≠ (94 * (6 * (5857 + (k-5857)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 6048
  · skip
    have he : 5953 + (k - 5953) = k := by omega
    have hh := checkedBlock5953 ⟨k-5953, by omega⟩
    change (Nat.sqrt (94 * (6 * (5953 + (k-5953)))^2 + 1))^2 ≠ (94 * (6 * (5953 + (k-5953)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 6144
  · skip
    have he : 6049 + (k - 6049) = k := by omega
    have hh := checkedBlock6049 ⟨k-6049, by omega⟩
    change (Nat.sqrt (94 * (6 * (6049 + (k-6049)))^2 + 1))^2 ≠ (94 * (6 * (6049 + (k-6049)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 6240
  · skip
    have he : 6145 + (k - 6145) = k := by omega
    have hh := checkedBlock6145 ⟨k-6145, by omega⟩
    change (Nat.sqrt (94 * (6 * (6145 + (k-6145)))^2 + 1))^2 ≠ (94 * (6 * (6145 + (k-6145)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 6336
  · skip
    have he : 6241 + (k - 6241) = k := by omega
    have hh := checkedBlock6241 ⟨k-6241, by omega⟩
    change (Nat.sqrt (94 * (6 * (6241 + (k-6241)))^2 + 1))^2 ≠ (94 * (6 * (6241 + (k-6241)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 6432
  · skip
    have he : 6337 + (k - 6337) = k := by omega
    have hh := checkedBlock6337 ⟨k-6337, by omega⟩
    change (Nat.sqrt (94 * (6 * (6337 + (k-6337)))^2 + 1))^2 ≠ (94 * (6 * (6337 + (k-6337)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 6528
  · skip
    have he : 6433 + (k - 6433) = k := by omega
    have hh := checkedBlock6433 ⟨k-6433, by omega⟩
    change (Nat.sqrt (94 * (6 * (6433 + (k-6433)))^2 + 1))^2 ≠ (94 * (6 * (6433 + (k-6433)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 6624
  · skip
    have he : 6529 + (k - 6529) = k := by omega
    have hh := checkedBlock6529 ⟨k-6529, by omega⟩
    change (Nat.sqrt (94 * (6 * (6529 + (k-6529)))^2 + 1))^2 ≠ (94 * (6 * (6529 + (k-6529)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 6625 + (k - 6625) = k := by omega
  have hh := checkedBlock6625 ⟨k-6625, by omega⟩
  change (Nat.sqrt (94 * (6 * (6625 + (k-6625)))^2 + 1))^2 ≠ (94 * (6 * (6625 + (k-6625)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk6721 (k : ℕ) (hl : 6721 ≤ k) (hu : k ≤ 7680) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 6816
  · skip
    have he : 6721 + (k - 6721) = k := by omega
    have hh := checkedBlock6721 ⟨k-6721, by omega⟩
    change (Nat.sqrt (94 * (6 * (6721 + (k-6721)))^2 + 1))^2 ≠ (94 * (6 * (6721 + (k-6721)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 6912
  · skip
    have he : 6817 + (k - 6817) = k := by omega
    have hh := checkedBlock6817 ⟨k-6817, by omega⟩
    change (Nat.sqrt (94 * (6 * (6817 + (k-6817)))^2 + 1))^2 ≠ (94 * (6 * (6817 + (k-6817)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 7008
  · skip
    have he : 6913 + (k - 6913) = k := by omega
    have hh := checkedBlock6913 ⟨k-6913, by omega⟩
    change (Nat.sqrt (94 * (6 * (6913 + (k-6913)))^2 + 1))^2 ≠ (94 * (6 * (6913 + (k-6913)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 7104
  · skip
    have he : 7009 + (k - 7009) = k := by omega
    have hh := checkedBlock7009 ⟨k-7009, by omega⟩
    change (Nat.sqrt (94 * (6 * (7009 + (k-7009)))^2 + 1))^2 ≠ (94 * (6 * (7009 + (k-7009)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 7200
  · skip
    have he : 7105 + (k - 7105) = k := by omega
    have hh := checkedBlock7105 ⟨k-7105, by omega⟩
    change (Nat.sqrt (94 * (6 * (7105 + (k-7105)))^2 + 1))^2 ≠ (94 * (6 * (7105 + (k-7105)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 7296
  · skip
    have he : 7201 + (k - 7201) = k := by omega
    have hh := checkedBlock7201 ⟨k-7201, by omega⟩
    change (Nat.sqrt (94 * (6 * (7201 + (k-7201)))^2 + 1))^2 ≠ (94 * (6 * (7201 + (k-7201)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 7392
  · skip
    have he : 7297 + (k - 7297) = k := by omega
    have hh := checkedBlock7297 ⟨k-7297, by omega⟩
    change (Nat.sqrt (94 * (6 * (7297 + (k-7297)))^2 + 1))^2 ≠ (94 * (6 * (7297 + (k-7297)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 7488
  · skip
    have he : 7393 + (k - 7393) = k := by omega
    have hh := checkedBlock7393 ⟨k-7393, by omega⟩
    change (Nat.sqrt (94 * (6 * (7393 + (k-7393)))^2 + 1))^2 ≠ (94 * (6 * (7393 + (k-7393)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 7584
  · skip
    have he : 7489 + (k - 7489) = k := by omega
    have hh := checkedBlock7489 ⟨k-7489, by omega⟩
    change (Nat.sqrt (94 * (6 * (7489 + (k-7489)))^2 + 1))^2 ≠ (94 * (6 * (7489 + (k-7489)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 7585 + (k - 7585) = k := by omega
  have hh := checkedBlock7585 ⟨k-7585, by omega⟩
  change (Nat.sqrt (94 * (6 * (7585 + (k-7585)))^2 + 1))^2 ≠ (94 * (6 * (7585 + (k-7585)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk7681 (k : ℕ) (hl : 7681 ≤ k) (hu : k ≤ 8640) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 7776
  · skip
    have he : 7681 + (k - 7681) = k := by omega
    have hh := checkedBlock7681 ⟨k-7681, by omega⟩
    change (Nat.sqrt (94 * (6 * (7681 + (k-7681)))^2 + 1))^2 ≠ (94 * (6 * (7681 + (k-7681)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 7872
  · skip
    have he : 7777 + (k - 7777) = k := by omega
    have hh := checkedBlock7777 ⟨k-7777, by omega⟩
    change (Nat.sqrt (94 * (6 * (7777 + (k-7777)))^2 + 1))^2 ≠ (94 * (6 * (7777 + (k-7777)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 7968
  · skip
    have he : 7873 + (k - 7873) = k := by omega
    have hh := checkedBlock7873 ⟨k-7873, by omega⟩
    change (Nat.sqrt (94 * (6 * (7873 + (k-7873)))^2 + 1))^2 ≠ (94 * (6 * (7873 + (k-7873)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 8064
  · skip
    have he : 7969 + (k - 7969) = k := by omega
    have hh := checkedBlock7969 ⟨k-7969, by omega⟩
    change (Nat.sqrt (94 * (6 * (7969 + (k-7969)))^2 + 1))^2 ≠ (94 * (6 * (7969 + (k-7969)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 8160
  · skip
    have he : 8065 + (k - 8065) = k := by omega
    have hh := checkedBlock8065 ⟨k-8065, by omega⟩
    change (Nat.sqrt (94 * (6 * (8065 + (k-8065)))^2 + 1))^2 ≠ (94 * (6 * (8065 + (k-8065)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 8256
  · skip
    have he : 8161 + (k - 8161) = k := by omega
    have hh := checkedBlock8161 ⟨k-8161, by omega⟩
    change (Nat.sqrt (94 * (6 * (8161 + (k-8161)))^2 + 1))^2 ≠ (94 * (6 * (8161 + (k-8161)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 8352
  · skip
    have he : 8257 + (k - 8257) = k := by omega
    have hh := checkedBlock8257 ⟨k-8257, by omega⟩
    change (Nat.sqrt (94 * (6 * (8257 + (k-8257)))^2 + 1))^2 ≠ (94 * (6 * (8257 + (k-8257)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 8448
  · skip
    have he : 8353 + (k - 8353) = k := by omega
    have hh := checkedBlock8353 ⟨k-8353, by omega⟩
    change (Nat.sqrt (94 * (6 * (8353 + (k-8353)))^2 + 1))^2 ≠ (94 * (6 * (8353 + (k-8353)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 8544
  · skip
    have he : 8449 + (k - 8449) = k := by omega
    have hh := checkedBlock8449 ⟨k-8449, by omega⟩
    change (Nat.sqrt (94 * (6 * (8449 + (k-8449)))^2 + 1))^2 ≠ (94 * (6 * (8449 + (k-8449)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 8545 + (k - 8545) = k := by omega
  have hh := checkedBlock8545 ⟨k-8545, by omega⟩
  change (Nat.sqrt (94 * (6 * (8545 + (k-8545)))^2 + 1))^2 ≠ (94 * (6 * (8545 + (k-8545)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk8641 (k : ℕ) (hl : 8641 ≤ k) (hu : k ≤ 9600) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 8736
  · skip
    have he : 8641 + (k - 8641) = k := by omega
    have hh := checkedBlock8641 ⟨k-8641, by omega⟩
    change (Nat.sqrt (94 * (6 * (8641 + (k-8641)))^2 + 1))^2 ≠ (94 * (6 * (8641 + (k-8641)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 8832
  · skip
    have he : 8737 + (k - 8737) = k := by omega
    have hh := checkedBlock8737 ⟨k-8737, by omega⟩
    change (Nat.sqrt (94 * (6 * (8737 + (k-8737)))^2 + 1))^2 ≠ (94 * (6 * (8737 + (k-8737)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 8928
  · skip
    have he : 8833 + (k - 8833) = k := by omega
    have hh := checkedBlock8833 ⟨k-8833, by omega⟩
    change (Nat.sqrt (94 * (6 * (8833 + (k-8833)))^2 + 1))^2 ≠ (94 * (6 * (8833 + (k-8833)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 9024
  · skip
    have he : 8929 + (k - 8929) = k := by omega
    have hh := checkedBlock8929 ⟨k-8929, by omega⟩
    change (Nat.sqrt (94 * (6 * (8929 + (k-8929)))^2 + 1))^2 ≠ (94 * (6 * (8929 + (k-8929)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 9120
  · skip
    have he : 9025 + (k - 9025) = k := by omega
    have hh := checkedBlock9025 ⟨k-9025, by omega⟩
    change (Nat.sqrt (94 * (6 * (9025 + (k-9025)))^2 + 1))^2 ≠ (94 * (6 * (9025 + (k-9025)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 9216
  · skip
    have he : 9121 + (k - 9121) = k := by omega
    have hh := checkedBlock9121 ⟨k-9121, by omega⟩
    change (Nat.sqrt (94 * (6 * (9121 + (k-9121)))^2 + 1))^2 ≠ (94 * (6 * (9121 + (k-9121)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 9312
  · skip
    have he : 9217 + (k - 9217) = k := by omega
    have hh := checkedBlock9217 ⟨k-9217, by omega⟩
    change (Nat.sqrt (94 * (6 * (9217 + (k-9217)))^2 + 1))^2 ≠ (94 * (6 * (9217 + (k-9217)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 9408
  · skip
    have he : 9313 + (k - 9313) = k := by omega
    have hh := checkedBlock9313 ⟨k-9313, by omega⟩
    change (Nat.sqrt (94 * (6 * (9313 + (k-9313)))^2 + 1))^2 ≠ (94 * (6 * (9313 + (k-9313)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 9504
  · skip
    have he : 9409 + (k - 9409) = k := by omega
    have hh := checkedBlock9409 ⟨k-9409, by omega⟩
    change (Nat.sqrt (94 * (6 * (9409 + (k-9409)))^2 + 1))^2 ≠ (94 * (6 * (9409 + (k-9409)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 9505 + (k - 9505) = k := by omega
  have hh := checkedBlock9505 ⟨k-9505, by omega⟩
  change (Nat.sqrt (94 * (6 * (9505 + (k-9505)))^2 + 1))^2 ≠ (94 * (6 * (9505 + (k-9505)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk9601 (k : ℕ) (hl : 9601 ≤ k) (hu : k ≤ 10560) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 9696
  · skip
    have he : 9601 + (k - 9601) = k := by omega
    have hh := checkedBlock9601 ⟨k-9601, by omega⟩
    change (Nat.sqrt (94 * (6 * (9601 + (k-9601)))^2 + 1))^2 ≠ (94 * (6 * (9601 + (k-9601)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 9792
  · skip
    have he : 9697 + (k - 9697) = k := by omega
    have hh := checkedBlock9697 ⟨k-9697, by omega⟩
    change (Nat.sqrt (94 * (6 * (9697 + (k-9697)))^2 + 1))^2 ≠ (94 * (6 * (9697 + (k-9697)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 9888
  · skip
    have he : 9793 + (k - 9793) = k := by omega
    have hh := checkedBlock9793 ⟨k-9793, by omega⟩
    change (Nat.sqrt (94 * (6 * (9793 + (k-9793)))^2 + 1))^2 ≠ (94 * (6 * (9793 + (k-9793)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 9984
  · skip
    have he : 9889 + (k - 9889) = k := by omega
    have hh := checkedBlock9889 ⟨k-9889, by omega⟩
    change (Nat.sqrt (94 * (6 * (9889 + (k-9889)))^2 + 1))^2 ≠ (94 * (6 * (9889 + (k-9889)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 10080
  · skip
    have he : 9985 + (k - 9985) = k := by omega
    have hh := checkedBlock9985 ⟨k-9985, by omega⟩
    change (Nat.sqrt (94 * (6 * (9985 + (k-9985)))^2 + 1))^2 ≠ (94 * (6 * (9985 + (k-9985)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 10176
  · skip
    have he : 10081 + (k - 10081) = k := by omega
    have hh := checkedBlock10081 ⟨k-10081, by omega⟩
    change (Nat.sqrt (94 * (6 * (10081 + (k-10081)))^2 + 1))^2 ≠ (94 * (6 * (10081 + (k-10081)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 10272
  · skip
    have he : 10177 + (k - 10177) = k := by omega
    have hh := checkedBlock10177 ⟨k-10177, by omega⟩
    change (Nat.sqrt (94 * (6 * (10177 + (k-10177)))^2 + 1))^2 ≠ (94 * (6 * (10177 + (k-10177)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 10368
  · skip
    have he : 10273 + (k - 10273) = k := by omega
    have hh := checkedBlock10273 ⟨k-10273, by omega⟩
    change (Nat.sqrt (94 * (6 * (10273 + (k-10273)))^2 + 1))^2 ≠ (94 * (6 * (10273 + (k-10273)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 10464
  · skip
    have he : 10369 + (k - 10369) = k := by omega
    have hh := checkedBlock10369 ⟨k-10369, by omega⟩
    change (Nat.sqrt (94 * (6 * (10369 + (k-10369)))^2 + 1))^2 ≠ (94 * (6 * (10369 + (k-10369)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 10465 + (k - 10465) = k := by omega
  have hh := checkedBlock10465 ⟨k-10465, by omega⟩
  change (Nat.sqrt (94 * (6 * (10465 + (k-10465)))^2 + 1))^2 ≠ (94 * (6 * (10465 + (k-10465)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk10561 (k : ℕ) (hl : 10561 ≤ k) (hu : k ≤ 11520) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 10656
  · skip
    have he : 10561 + (k - 10561) = k := by omega
    have hh := checkedBlock10561 ⟨k-10561, by omega⟩
    change (Nat.sqrt (94 * (6 * (10561 + (k-10561)))^2 + 1))^2 ≠ (94 * (6 * (10561 + (k-10561)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 10752
  · skip
    have he : 10657 + (k - 10657) = k := by omega
    have hh := checkedBlock10657 ⟨k-10657, by omega⟩
    change (Nat.sqrt (94 * (6 * (10657 + (k-10657)))^2 + 1))^2 ≠ (94 * (6 * (10657 + (k-10657)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 10848
  · skip
    have he : 10753 + (k - 10753) = k := by omega
    have hh := checkedBlock10753 ⟨k-10753, by omega⟩
    change (Nat.sqrt (94 * (6 * (10753 + (k-10753)))^2 + 1))^2 ≠ (94 * (6 * (10753 + (k-10753)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 10944
  · skip
    have he : 10849 + (k - 10849) = k := by omega
    have hh := checkedBlock10849 ⟨k-10849, by omega⟩
    change (Nat.sqrt (94 * (6 * (10849 + (k-10849)))^2 + 1))^2 ≠ (94 * (6 * (10849 + (k-10849)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 11040
  · skip
    have he : 10945 + (k - 10945) = k := by omega
    have hh := checkedBlock10945 ⟨k-10945, by omega⟩
    change (Nat.sqrt (94 * (6 * (10945 + (k-10945)))^2 + 1))^2 ≠ (94 * (6 * (10945 + (k-10945)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 11136
  · skip
    have he : 11041 + (k - 11041) = k := by omega
    have hh := checkedBlock11041 ⟨k-11041, by omega⟩
    change (Nat.sqrt (94 * (6 * (11041 + (k-11041)))^2 + 1))^2 ≠ (94 * (6 * (11041 + (k-11041)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 11232
  · skip
    have he : 11137 + (k - 11137) = k := by omega
    have hh := checkedBlock11137 ⟨k-11137, by omega⟩
    change (Nat.sqrt (94 * (6 * (11137 + (k-11137)))^2 + 1))^2 ≠ (94 * (6 * (11137 + (k-11137)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 11328
  · skip
    have he : 11233 + (k - 11233) = k := by omega
    have hh := checkedBlock11233 ⟨k-11233, by omega⟩
    change (Nat.sqrt (94 * (6 * (11233 + (k-11233)))^2 + 1))^2 ≠ (94 * (6 * (11233 + (k-11233)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 11424
  · skip
    have he : 11329 + (k - 11329) = k := by omega
    have hh := checkedBlock11329 ⟨k-11329, by omega⟩
    change (Nat.sqrt (94 * (6 * (11329 + (k-11329)))^2 + 1))^2 ≠ (94 * (6 * (11329 + (k-11329)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 11425 + (k - 11425) = k := by omega
  have hh := checkedBlock11425 ⟨k-11425, by omega⟩
  change (Nat.sqrt (94 * (6 * (11425 + (k-11425)))^2 + 1))^2 ≠ (94 * (6 * (11425 + (k-11425)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk11521 (k : ℕ) (hl : 11521 ≤ k) (hu : k ≤ 12480) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 11616
  · skip
    have he : 11521 + (k - 11521) = k := by omega
    have hh := checkedBlock11521 ⟨k-11521, by omega⟩
    change (Nat.sqrt (94 * (6 * (11521 + (k-11521)))^2 + 1))^2 ≠ (94 * (6 * (11521 + (k-11521)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 11712
  · skip
    have he : 11617 + (k - 11617) = k := by omega
    have hh := checkedBlock11617 ⟨k-11617, by omega⟩
    change (Nat.sqrt (94 * (6 * (11617 + (k-11617)))^2 + 1))^2 ≠ (94 * (6 * (11617 + (k-11617)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 11808
  · skip
    have he : 11713 + (k - 11713) = k := by omega
    have hh := checkedBlock11713 ⟨k-11713, by omega⟩
    change (Nat.sqrt (94 * (6 * (11713 + (k-11713)))^2 + 1))^2 ≠ (94 * (6 * (11713 + (k-11713)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 11904
  · skip
    have he : 11809 + (k - 11809) = k := by omega
    have hh := checkedBlock11809 ⟨k-11809, by omega⟩
    change (Nat.sqrt (94 * (6 * (11809 + (k-11809)))^2 + 1))^2 ≠ (94 * (6 * (11809 + (k-11809)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 12000
  · skip
    have he : 11905 + (k - 11905) = k := by omega
    have hh := checkedBlock11905 ⟨k-11905, by omega⟩
    change (Nat.sqrt (94 * (6 * (11905 + (k-11905)))^2 + 1))^2 ≠ (94 * (6 * (11905 + (k-11905)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 12096
  · skip
    have he : 12001 + (k - 12001) = k := by omega
    have hh := checkedBlock12001 ⟨k-12001, by omega⟩
    change (Nat.sqrt (94 * (6 * (12001 + (k-12001)))^2 + 1))^2 ≠ (94 * (6 * (12001 + (k-12001)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 12192
  · skip
    have he : 12097 + (k - 12097) = k := by omega
    have hh := checkedBlock12097 ⟨k-12097, by omega⟩
    change (Nat.sqrt (94 * (6 * (12097 + (k-12097)))^2 + 1))^2 ≠ (94 * (6 * (12097 + (k-12097)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 12288
  · skip
    have he : 12193 + (k - 12193) = k := by omega
    have hh := checkedBlock12193 ⟨k-12193, by omega⟩
    change (Nat.sqrt (94 * (6 * (12193 + (k-12193)))^2 + 1))^2 ≠ (94 * (6 * (12193 + (k-12193)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 12384
  · skip
    have he : 12289 + (k - 12289) = k := by omega
    have hh := checkedBlock12289 ⟨k-12289, by omega⟩
    change (Nat.sqrt (94 * (6 * (12289 + (k-12289)))^2 + 1))^2 ≠ (94 * (6 * (12289 + (k-12289)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 12385 + (k - 12385) = k := by omega
  have hh := checkedBlock12385 ⟨k-12385, by omega⟩
  change (Nat.sqrt (94 * (6 * (12385 + (k-12385)))^2 + 1))^2 ≠ (94 * (6 * (12385 + (k-12385)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk12481 (k : ℕ) (hl : 12481 ≤ k) (hu : k ≤ 13440) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 12576
  · skip
    have he : 12481 + (k - 12481) = k := by omega
    have hh := checkedBlock12481 ⟨k-12481, by omega⟩
    change (Nat.sqrt (94 * (6 * (12481 + (k-12481)))^2 + 1))^2 ≠ (94 * (6 * (12481 + (k-12481)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 12672
  · skip
    have he : 12577 + (k - 12577) = k := by omega
    have hh := checkedBlock12577 ⟨k-12577, by omega⟩
    change (Nat.sqrt (94 * (6 * (12577 + (k-12577)))^2 + 1))^2 ≠ (94 * (6 * (12577 + (k-12577)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 12768
  · skip
    have he : 12673 + (k - 12673) = k := by omega
    have hh := checkedBlock12673 ⟨k-12673, by omega⟩
    change (Nat.sqrt (94 * (6 * (12673 + (k-12673)))^2 + 1))^2 ≠ (94 * (6 * (12673 + (k-12673)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 12864
  · skip
    have he : 12769 + (k - 12769) = k := by omega
    have hh := checkedBlock12769 ⟨k-12769, by omega⟩
    change (Nat.sqrt (94 * (6 * (12769 + (k-12769)))^2 + 1))^2 ≠ (94 * (6 * (12769 + (k-12769)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 12960
  · skip
    have he : 12865 + (k - 12865) = k := by omega
    have hh := checkedBlock12865 ⟨k-12865, by omega⟩
    change (Nat.sqrt (94 * (6 * (12865 + (k-12865)))^2 + 1))^2 ≠ (94 * (6 * (12865 + (k-12865)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 13056
  · skip
    have he : 12961 + (k - 12961) = k := by omega
    have hh := checkedBlock12961 ⟨k-12961, by omega⟩
    change (Nat.sqrt (94 * (6 * (12961 + (k-12961)))^2 + 1))^2 ≠ (94 * (6 * (12961 + (k-12961)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 13152
  · skip
    have he : 13057 + (k - 13057) = k := by omega
    have hh := checkedBlock13057 ⟨k-13057, by omega⟩
    change (Nat.sqrt (94 * (6 * (13057 + (k-13057)))^2 + 1))^2 ≠ (94 * (6 * (13057 + (k-13057)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 13248
  · skip
    have he : 13153 + (k - 13153) = k := by omega
    have hh := checkedBlock13153 ⟨k-13153, by omega⟩
    change (Nat.sqrt (94 * (6 * (13153 + (k-13153)))^2 + 1))^2 ≠ (94 * (6 * (13153 + (k-13153)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 13344
  · skip
    have he : 13249 + (k - 13249) = k := by omega
    have hh := checkedBlock13249 ⟨k-13249, by omega⟩
    change (Nat.sqrt (94 * (6 * (13249 + (k-13249)))^2 + 1))^2 ≠ (94 * (6 * (13249 + (k-13249)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 13345 + (k - 13345) = k := by omega
  have hh := checkedBlock13345 ⟨k-13345, by omega⟩
  change (Nat.sqrt (94 * (6 * (13345 + (k-13345)))^2 + 1))^2 ≠ (94 * (6 * (13345 + (k-13345)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk13441 (k : ℕ) (hl : 13441 ≤ k) (hu : k ≤ 14400) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 13536
  · skip
    have he : 13441 + (k - 13441) = k := by omega
    have hh := checkedBlock13441 ⟨k-13441, by omega⟩
    change (Nat.sqrt (94 * (6 * (13441 + (k-13441)))^2 + 1))^2 ≠ (94 * (6 * (13441 + (k-13441)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 13632
  · skip
    have he : 13537 + (k - 13537) = k := by omega
    have hh := checkedBlock13537 ⟨k-13537, by omega⟩
    change (Nat.sqrt (94 * (6 * (13537 + (k-13537)))^2 + 1))^2 ≠ (94 * (6 * (13537 + (k-13537)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 13728
  · skip
    have he : 13633 + (k - 13633) = k := by omega
    have hh := checkedBlock13633 ⟨k-13633, by omega⟩
    change (Nat.sqrt (94 * (6 * (13633 + (k-13633)))^2 + 1))^2 ≠ (94 * (6 * (13633 + (k-13633)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 13824
  · skip
    have he : 13729 + (k - 13729) = k := by omega
    have hh := checkedBlock13729 ⟨k-13729, by omega⟩
    change (Nat.sqrt (94 * (6 * (13729 + (k-13729)))^2 + 1))^2 ≠ (94 * (6 * (13729 + (k-13729)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 13920
  · skip
    have he : 13825 + (k - 13825) = k := by omega
    have hh := checkedBlock13825 ⟨k-13825, by omega⟩
    change (Nat.sqrt (94 * (6 * (13825 + (k-13825)))^2 + 1))^2 ≠ (94 * (6 * (13825 + (k-13825)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 14016
  · skip
    have he : 13921 + (k - 13921) = k := by omega
    have hh := checkedBlock13921 ⟨k-13921, by omega⟩
    change (Nat.sqrt (94 * (6 * (13921 + (k-13921)))^2 + 1))^2 ≠ (94 * (6 * (13921 + (k-13921)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 14112
  · skip
    have he : 14017 + (k - 14017) = k := by omega
    have hh := checkedBlock14017 ⟨k-14017, by omega⟩
    change (Nat.sqrt (94 * (6 * (14017 + (k-14017)))^2 + 1))^2 ≠ (94 * (6 * (14017 + (k-14017)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 14208
  · skip
    have he : 14113 + (k - 14113) = k := by omega
    have hh := checkedBlock14113 ⟨k-14113, by omega⟩
    change (Nat.sqrt (94 * (6 * (14113 + (k-14113)))^2 + 1))^2 ≠ (94 * (6 * (14113 + (k-14113)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 14304
  · skip
    have he : 14209 + (k - 14209) = k := by omega
    have hh := checkedBlock14209 ⟨k-14209, by omega⟩
    change (Nat.sqrt (94 * (6 * (14209 + (k-14209)))^2 + 1))^2 ≠ (94 * (6 * (14209 + (k-14209)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 14305 + (k - 14305) = k := by omega
  have hh := checkedBlock14305 ⟨k-14305, by omega⟩
  change (Nat.sqrt (94 * (6 * (14305 + (k-14305)))^2 + 1))^2 ≠ (94 * (6 * (14305 + (k-14305)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk14401 (k : ℕ) (hl : 14401 ≤ k) (hu : k ≤ 15360) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 14496
  · skip
    have he : 14401 + (k - 14401) = k := by omega
    have hh := checkedBlock14401 ⟨k-14401, by omega⟩
    change (Nat.sqrt (94 * (6 * (14401 + (k-14401)))^2 + 1))^2 ≠ (94 * (6 * (14401 + (k-14401)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 14592
  · skip
    have he : 14497 + (k - 14497) = k := by omega
    have hh := checkedBlock14497 ⟨k-14497, by omega⟩
    change (Nat.sqrt (94 * (6 * (14497 + (k-14497)))^2 + 1))^2 ≠ (94 * (6 * (14497 + (k-14497)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 14688
  · skip
    have he : 14593 + (k - 14593) = k := by omega
    have hh := checkedBlock14593 ⟨k-14593, by omega⟩
    change (Nat.sqrt (94 * (6 * (14593 + (k-14593)))^2 + 1))^2 ≠ (94 * (6 * (14593 + (k-14593)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 14784
  · skip
    have he : 14689 + (k - 14689) = k := by omega
    have hh := checkedBlock14689 ⟨k-14689, by omega⟩
    change (Nat.sqrt (94 * (6 * (14689 + (k-14689)))^2 + 1))^2 ≠ (94 * (6 * (14689 + (k-14689)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 14880
  · skip
    have he : 14785 + (k - 14785) = k := by omega
    have hh := checkedBlock14785 ⟨k-14785, by omega⟩
    change (Nat.sqrt (94 * (6 * (14785 + (k-14785)))^2 + 1))^2 ≠ (94 * (6 * (14785 + (k-14785)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 14976
  · skip
    have he : 14881 + (k - 14881) = k := by omega
    have hh := checkedBlock14881 ⟨k-14881, by omega⟩
    change (Nat.sqrt (94 * (6 * (14881 + (k-14881)))^2 + 1))^2 ≠ (94 * (6 * (14881 + (k-14881)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 15072
  · skip
    have he : 14977 + (k - 14977) = k := by omega
    have hh := checkedBlock14977 ⟨k-14977, by omega⟩
    change (Nat.sqrt (94 * (6 * (14977 + (k-14977)))^2 + 1))^2 ≠ (94 * (6 * (14977 + (k-14977)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 15168
  · skip
    have he : 15073 + (k - 15073) = k := by omega
    have hh := checkedBlock15073 ⟨k-15073, by omega⟩
    change (Nat.sqrt (94 * (6 * (15073 + (k-15073)))^2 + 1))^2 ≠ (94 * (6 * (15073 + (k-15073)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 15264
  · skip
    have he : 15169 + (k - 15169) = k := by omega
    have hh := checkedBlock15169 ⟨k-15169, by omega⟩
    change (Nat.sqrt (94 * (6 * (15169 + (k-15169)))^2 + 1))^2 ≠ (94 * (6 * (15169 + (k-15169)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 15265 + (k - 15265) = k := by omega
  have hh := checkedBlock15265 ⟨k-15265, by omega⟩
  change (Nat.sqrt (94 * (6 * (15265 + (k-15265)))^2 + 1))^2 ≠ (94 * (6 * (15265 + (k-15265)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk15361 (k : ℕ) (hl : 15361 ≤ k) (hu : k ≤ 16320) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 15456
  · skip
    have he : 15361 + (k - 15361) = k := by omega
    have hh := checkedBlock15361 ⟨k-15361, by omega⟩
    change (Nat.sqrt (94 * (6 * (15361 + (k-15361)))^2 + 1))^2 ≠ (94 * (6 * (15361 + (k-15361)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 15552
  · skip
    have he : 15457 + (k - 15457) = k := by omega
    have hh := checkedBlock15457 ⟨k-15457, by omega⟩
    change (Nat.sqrt (94 * (6 * (15457 + (k-15457)))^2 + 1))^2 ≠ (94 * (6 * (15457 + (k-15457)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 15648
  · skip
    have he : 15553 + (k - 15553) = k := by omega
    have hh := checkedBlock15553 ⟨k-15553, by omega⟩
    change (Nat.sqrt (94 * (6 * (15553 + (k-15553)))^2 + 1))^2 ≠ (94 * (6 * (15553 + (k-15553)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 15744
  · skip
    have he : 15649 + (k - 15649) = k := by omega
    have hh := checkedBlock15649 ⟨k-15649, by omega⟩
    change (Nat.sqrt (94 * (6 * (15649 + (k-15649)))^2 + 1))^2 ≠ (94 * (6 * (15649 + (k-15649)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 15840
  · skip
    have he : 15745 + (k - 15745) = k := by omega
    have hh := checkedBlock15745 ⟨k-15745, by omega⟩
    change (Nat.sqrt (94 * (6 * (15745 + (k-15745)))^2 + 1))^2 ≠ (94 * (6 * (15745 + (k-15745)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 15936
  · skip
    have he : 15841 + (k - 15841) = k := by omega
    have hh := checkedBlock15841 ⟨k-15841, by omega⟩
    change (Nat.sqrt (94 * (6 * (15841 + (k-15841)))^2 + 1))^2 ≠ (94 * (6 * (15841 + (k-15841)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 16032
  · skip
    have he : 15937 + (k - 15937) = k := by omega
    have hh := checkedBlock15937 ⟨k-15937, by omega⟩
    change (Nat.sqrt (94 * (6 * (15937 + (k-15937)))^2 + 1))^2 ≠ (94 * (6 * (15937 + (k-15937)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 16128
  · skip
    have he : 16033 + (k - 16033) = k := by omega
    have hh := checkedBlock16033 ⟨k-16033, by omega⟩
    change (Nat.sqrt (94 * (6 * (16033 + (k-16033)))^2 + 1))^2 ≠ (94 * (6 * (16033 + (k-16033)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 16224
  · skip
    have he : 16129 + (k - 16129) = k := by omega
    have hh := checkedBlock16129 ⟨k-16129, by omega⟩
    change (Nat.sqrt (94 * (6 * (16129 + (k-16129)))^2 + 1))^2 ≠ (94 * (6 * (16129 + (k-16129)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 16225 + (k - 16225) = k := by omega
  have hh := checkedBlock16225 ⟨k-16225, by omega⟩
  change (Nat.sqrt (94 * (6 * (16225 + (k-16225)))^2 + 1))^2 ≠ (94 * (6 * (16225 + (k-16225)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk16321 (k : ℕ) (hl : 16321 ≤ k) (hu : k ≤ 17280) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 16416
  · skip
    have he : 16321 + (k - 16321) = k := by omega
    have hh := checkedBlock16321 ⟨k-16321, by omega⟩
    change (Nat.sqrt (94 * (6 * (16321 + (k-16321)))^2 + 1))^2 ≠ (94 * (6 * (16321 + (k-16321)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 16512
  · skip
    have he : 16417 + (k - 16417) = k := by omega
    have hh := checkedBlock16417 ⟨k-16417, by omega⟩
    change (Nat.sqrt (94 * (6 * (16417 + (k-16417)))^2 + 1))^2 ≠ (94 * (6 * (16417 + (k-16417)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 16608
  · skip
    have he : 16513 + (k - 16513) = k := by omega
    have hh := checkedBlock16513 ⟨k-16513, by omega⟩
    change (Nat.sqrt (94 * (6 * (16513 + (k-16513)))^2 + 1))^2 ≠ (94 * (6 * (16513 + (k-16513)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 16704
  · skip
    have he : 16609 + (k - 16609) = k := by omega
    have hh := checkedBlock16609 ⟨k-16609, by omega⟩
    change (Nat.sqrt (94 * (6 * (16609 + (k-16609)))^2 + 1))^2 ≠ (94 * (6 * (16609 + (k-16609)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 16800
  · skip
    have he : 16705 + (k - 16705) = k := by omega
    have hh := checkedBlock16705 ⟨k-16705, by omega⟩
    change (Nat.sqrt (94 * (6 * (16705 + (k-16705)))^2 + 1))^2 ≠ (94 * (6 * (16705 + (k-16705)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 16896
  · skip
    have he : 16801 + (k - 16801) = k := by omega
    have hh := checkedBlock16801 ⟨k-16801, by omega⟩
    change (Nat.sqrt (94 * (6 * (16801 + (k-16801)))^2 + 1))^2 ≠ (94 * (6 * (16801 + (k-16801)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 16992
  · skip
    have he : 16897 + (k - 16897) = k := by omega
    have hh := checkedBlock16897 ⟨k-16897, by omega⟩
    change (Nat.sqrt (94 * (6 * (16897 + (k-16897)))^2 + 1))^2 ≠ (94 * (6 * (16897 + (k-16897)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 17088
  · skip
    have he : 16993 + (k - 16993) = k := by omega
    have hh := checkedBlock16993 ⟨k-16993, by omega⟩
    change (Nat.sqrt (94 * (6 * (16993 + (k-16993)))^2 + 1))^2 ≠ (94 * (6 * (16993 + (k-16993)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 17184
  · skip
    have he : 17089 + (k - 17089) = k := by omega
    have hh := checkedBlock17089 ⟨k-17089, by omega⟩
    change (Nat.sqrt (94 * (6 * (17089 + (k-17089)))^2 + 1))^2 ≠ (94 * (6 * (17089 + (k-17089)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 17185 + (k - 17185) = k := by omega
  have hh := checkedBlock17185 ⟨k-17185, by omega⟩
  change (Nat.sqrt (94 * (6 * (17185 + (k-17185)))^2 + 1))^2 ≠ (94 * (6 * (17185 + (k-17185)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk17281 (k : ℕ) (hl : 17281 ≤ k) (hu : k ≤ 18240) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 17376
  · skip
    have he : 17281 + (k - 17281) = k := by omega
    have hh := checkedBlock17281 ⟨k-17281, by omega⟩
    change (Nat.sqrt (94 * (6 * (17281 + (k-17281)))^2 + 1))^2 ≠ (94 * (6 * (17281 + (k-17281)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 17472
  · skip
    have he : 17377 + (k - 17377) = k := by omega
    have hh := checkedBlock17377 ⟨k-17377, by omega⟩
    change (Nat.sqrt (94 * (6 * (17377 + (k-17377)))^2 + 1))^2 ≠ (94 * (6 * (17377 + (k-17377)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 17568
  · skip
    have he : 17473 + (k - 17473) = k := by omega
    have hh := checkedBlock17473 ⟨k-17473, by omega⟩
    change (Nat.sqrt (94 * (6 * (17473 + (k-17473)))^2 + 1))^2 ≠ (94 * (6 * (17473 + (k-17473)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 17664
  · skip
    have he : 17569 + (k - 17569) = k := by omega
    have hh := checkedBlock17569 ⟨k-17569, by omega⟩
    change (Nat.sqrt (94 * (6 * (17569 + (k-17569)))^2 + 1))^2 ≠ (94 * (6 * (17569 + (k-17569)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 17760
  · skip
    have he : 17665 + (k - 17665) = k := by omega
    have hh := checkedBlock17665 ⟨k-17665, by omega⟩
    change (Nat.sqrt (94 * (6 * (17665 + (k-17665)))^2 + 1))^2 ≠ (94 * (6 * (17665 + (k-17665)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 17856
  · skip
    have he : 17761 + (k - 17761) = k := by omega
    have hh := checkedBlock17761 ⟨k-17761, by omega⟩
    change (Nat.sqrt (94 * (6 * (17761 + (k-17761)))^2 + 1))^2 ≠ (94 * (6 * (17761 + (k-17761)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 17952
  · skip
    have he : 17857 + (k - 17857) = k := by omega
    have hh := checkedBlock17857 ⟨k-17857, by omega⟩
    change (Nat.sqrt (94 * (6 * (17857 + (k-17857)))^2 + 1))^2 ≠ (94 * (6 * (17857 + (k-17857)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 18048
  · skip
    have he : 17953 + (k - 17953) = k := by omega
    have hh := checkedBlock17953 ⟨k-17953, by omega⟩
    change (Nat.sqrt (94 * (6 * (17953 + (k-17953)))^2 + 1))^2 ≠ (94 * (6 * (17953 + (k-17953)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 18144
  · skip
    have he : 18049 + (k - 18049) = k := by omega
    have hh := checkedBlock18049 ⟨k-18049, by omega⟩
    change (Nat.sqrt (94 * (6 * (18049 + (k-18049)))^2 + 1))^2 ≠ (94 * (6 * (18049 + (k-18049)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 18145 + (k - 18145) = k := by omega
  have hh := checkedBlock18145 ⟨k-18145, by omega⟩
  change (Nat.sqrt (94 * (6 * (18145 + (k-18145)))^2 + 1))^2 ≠ (94 * (6 * (18145 + (k-18145)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk18241 (k : ℕ) (hl : 18241 ≤ k) (hu : k ≤ 19200) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 18336
  · skip
    have he : 18241 + (k - 18241) = k := by omega
    have hh := checkedBlock18241 ⟨k-18241, by omega⟩
    change (Nat.sqrt (94 * (6 * (18241 + (k-18241)))^2 + 1))^2 ≠ (94 * (6 * (18241 + (k-18241)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 18432
  · skip
    have he : 18337 + (k - 18337) = k := by omega
    have hh := checkedBlock18337 ⟨k-18337, by omega⟩
    change (Nat.sqrt (94 * (6 * (18337 + (k-18337)))^2 + 1))^2 ≠ (94 * (6 * (18337 + (k-18337)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 18528
  · skip
    have he : 18433 + (k - 18433) = k := by omega
    have hh := checkedBlock18433 ⟨k-18433, by omega⟩
    change (Nat.sqrt (94 * (6 * (18433 + (k-18433)))^2 + 1))^2 ≠ (94 * (6 * (18433 + (k-18433)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 18624
  · skip
    have he : 18529 + (k - 18529) = k := by omega
    have hh := checkedBlock18529 ⟨k-18529, by omega⟩
    change (Nat.sqrt (94 * (6 * (18529 + (k-18529)))^2 + 1))^2 ≠ (94 * (6 * (18529 + (k-18529)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 18720
  · skip
    have he : 18625 + (k - 18625) = k := by omega
    have hh := checkedBlock18625 ⟨k-18625, by omega⟩
    change (Nat.sqrt (94 * (6 * (18625 + (k-18625)))^2 + 1))^2 ≠ (94 * (6 * (18625 + (k-18625)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 18816
  · skip
    have he : 18721 + (k - 18721) = k := by omega
    have hh := checkedBlock18721 ⟨k-18721, by omega⟩
    change (Nat.sqrt (94 * (6 * (18721 + (k-18721)))^2 + 1))^2 ≠ (94 * (6 * (18721 + (k-18721)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 18912
  · skip
    have he : 18817 + (k - 18817) = k := by omega
    have hh := checkedBlock18817 ⟨k-18817, by omega⟩
    change (Nat.sqrt (94 * (6 * (18817 + (k-18817)))^2 + 1))^2 ≠ (94 * (6 * (18817 + (k-18817)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 19008
  · skip
    have he : 18913 + (k - 18913) = k := by omega
    have hh := checkedBlock18913 ⟨k-18913, by omega⟩
    change (Nat.sqrt (94 * (6 * (18913 + (k-18913)))^2 + 1))^2 ≠ (94 * (6 * (18913 + (k-18913)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 19104
  · skip
    have he : 19009 + (k - 19009) = k := by omega
    have hh := checkedBlock19009 ⟨k-19009, by omega⟩
    change (Nat.sqrt (94 * (6 * (19009 + (k-19009)))^2 + 1))^2 ≠ (94 * (6 * (19009 + (k-19009)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 19105 + (k - 19105) = k := by omega
  have hh := checkedBlock19105 ⟨k-19105, by omega⟩
  change (Nat.sqrt (94 * (6 * (19105 + (k-19105)))^2 + 1))^2 ≠ (94 * (6 * (19105 + (k-19105)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk19201 (k : ℕ) (hl : 19201 ≤ k) (hu : k ≤ 20160) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 19296
  · skip
    have he : 19201 + (k - 19201) = k := by omega
    have hh := checkedBlock19201 ⟨k-19201, by omega⟩
    change (Nat.sqrt (94 * (6 * (19201 + (k-19201)))^2 + 1))^2 ≠ (94 * (6 * (19201 + (k-19201)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 19392
  · skip
    have he : 19297 + (k - 19297) = k := by omega
    have hh := checkedBlock19297 ⟨k-19297, by omega⟩
    change (Nat.sqrt (94 * (6 * (19297 + (k-19297)))^2 + 1))^2 ≠ (94 * (6 * (19297 + (k-19297)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 19488
  · skip
    have he : 19393 + (k - 19393) = k := by omega
    have hh := checkedBlock19393 ⟨k-19393, by omega⟩
    change (Nat.sqrt (94 * (6 * (19393 + (k-19393)))^2 + 1))^2 ≠ (94 * (6 * (19393 + (k-19393)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 19584
  · skip
    have he : 19489 + (k - 19489) = k := by omega
    have hh := checkedBlock19489 ⟨k-19489, by omega⟩
    change (Nat.sqrt (94 * (6 * (19489 + (k-19489)))^2 + 1))^2 ≠ (94 * (6 * (19489 + (k-19489)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 19680
  · skip
    have he : 19585 + (k - 19585) = k := by omega
    have hh := checkedBlock19585 ⟨k-19585, by omega⟩
    change (Nat.sqrt (94 * (6 * (19585 + (k-19585)))^2 + 1))^2 ≠ (94 * (6 * (19585 + (k-19585)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 19776
  · skip
    have he : 19681 + (k - 19681) = k := by omega
    have hh := checkedBlock19681 ⟨k-19681, by omega⟩
    change (Nat.sqrt (94 * (6 * (19681 + (k-19681)))^2 + 1))^2 ≠ (94 * (6 * (19681 + (k-19681)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 19872
  · skip
    have he : 19777 + (k - 19777) = k := by omega
    have hh := checkedBlock19777 ⟨k-19777, by omega⟩
    change (Nat.sqrt (94 * (6 * (19777 + (k-19777)))^2 + 1))^2 ≠ (94 * (6 * (19777 + (k-19777)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 19968
  · skip
    have he : 19873 + (k - 19873) = k := by omega
    have hh := checkedBlock19873 ⟨k-19873, by omega⟩
    change (Nat.sqrt (94 * (6 * (19873 + (k-19873)))^2 + 1))^2 ≠ (94 * (6 * (19873 + (k-19873)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 20064
  · skip
    have he : 19969 + (k - 19969) = k := by omega
    have hh := checkedBlock19969 ⟨k-19969, by omega⟩
    change (Nat.sqrt (94 * (6 * (19969 + (k-19969)))^2 + 1))^2 ≠ (94 * (6 * (19969 + (k-19969)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 20065 + (k - 20065) = k := by omega
  have hh := checkedBlock20065 ⟨k-20065, by omega⟩
  change (Nat.sqrt (94 * (6 * (20065 + (k-20065)))^2 + 1))^2 ≠ (94 * (6 * (20065 + (k-20065)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk20161 (k : ℕ) (hl : 20161 ≤ k) (hu : k ≤ 21120) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 20256
  · skip
    have he : 20161 + (k - 20161) = k := by omega
    have hh := checkedBlock20161 ⟨k-20161, by omega⟩
    change (Nat.sqrt (94 * (6 * (20161 + (k-20161)))^2 + 1))^2 ≠ (94 * (6 * (20161 + (k-20161)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 20352
  · skip
    have he : 20257 + (k - 20257) = k := by omega
    have hh := checkedBlock20257 ⟨k-20257, by omega⟩
    change (Nat.sqrt (94 * (6 * (20257 + (k-20257)))^2 + 1))^2 ≠ (94 * (6 * (20257 + (k-20257)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 20448
  · skip
    have he : 20353 + (k - 20353) = k := by omega
    have hh := checkedBlock20353 ⟨k-20353, by omega⟩
    change (Nat.sqrt (94 * (6 * (20353 + (k-20353)))^2 + 1))^2 ≠ (94 * (6 * (20353 + (k-20353)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 20544
  · skip
    have he : 20449 + (k - 20449) = k := by omega
    have hh := checkedBlock20449 ⟨k-20449, by omega⟩
    change (Nat.sqrt (94 * (6 * (20449 + (k-20449)))^2 + 1))^2 ≠ (94 * (6 * (20449 + (k-20449)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 20640
  · skip
    have he : 20545 + (k - 20545) = k := by omega
    have hh := checkedBlock20545 ⟨k-20545, by omega⟩
    change (Nat.sqrt (94 * (6 * (20545 + (k-20545)))^2 + 1))^2 ≠ (94 * (6 * (20545 + (k-20545)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 20736
  · skip
    have he : 20641 + (k - 20641) = k := by omega
    have hh := checkedBlock20641 ⟨k-20641, by omega⟩
    change (Nat.sqrt (94 * (6 * (20641 + (k-20641)))^2 + 1))^2 ≠ (94 * (6 * (20641 + (k-20641)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 20832
  · skip
    have he : 20737 + (k - 20737) = k := by omega
    have hh := checkedBlock20737 ⟨k-20737, by omega⟩
    change (Nat.sqrt (94 * (6 * (20737 + (k-20737)))^2 + 1))^2 ≠ (94 * (6 * (20737 + (k-20737)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 20928
  · skip
    have he : 20833 + (k - 20833) = k := by omega
    have hh := checkedBlock20833 ⟨k-20833, by omega⟩
    change (Nat.sqrt (94 * (6 * (20833 + (k-20833)))^2 + 1))^2 ≠ (94 * (6 * (20833 + (k-20833)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 21024
  · skip
    have he : 20929 + (k - 20929) = k := by omega
    have hh := checkedBlock20929 ⟨k-20929, by omega⟩
    change (Nat.sqrt (94 * (6 * (20929 + (k-20929)))^2 + 1))^2 ≠ (94 * (6 * (20929 + (k-20929)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 21025 + (k - 21025) = k := by omega
  have hh := checkedBlock21025 ⟨k-21025, by omega⟩
  change (Nat.sqrt (94 * (6 * (21025 + (k-21025)))^2 + 1))^2 ≠ (94 * (6 * (21025 + (k-21025)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk21121 (k : ℕ) (hl : 21121 ≤ k) (hu : k ≤ 22080) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 21216
  · skip
    have he : 21121 + (k - 21121) = k := by omega
    have hh := checkedBlock21121 ⟨k-21121, by omega⟩
    change (Nat.sqrt (94 * (6 * (21121 + (k-21121)))^2 + 1))^2 ≠ (94 * (6 * (21121 + (k-21121)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 21312
  · skip
    have he : 21217 + (k - 21217) = k := by omega
    have hh := checkedBlock21217 ⟨k-21217, by omega⟩
    change (Nat.sqrt (94 * (6 * (21217 + (k-21217)))^2 + 1))^2 ≠ (94 * (6 * (21217 + (k-21217)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 21408
  · skip
    have he : 21313 + (k - 21313) = k := by omega
    have hh := checkedBlock21313 ⟨k-21313, by omega⟩
    change (Nat.sqrt (94 * (6 * (21313 + (k-21313)))^2 + 1))^2 ≠ (94 * (6 * (21313 + (k-21313)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 21504
  · skip
    have he : 21409 + (k - 21409) = k := by omega
    have hh := checkedBlock21409 ⟨k-21409, by omega⟩
    change (Nat.sqrt (94 * (6 * (21409 + (k-21409)))^2 + 1))^2 ≠ (94 * (6 * (21409 + (k-21409)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 21600
  · skip
    have he : 21505 + (k - 21505) = k := by omega
    have hh := checkedBlock21505 ⟨k-21505, by omega⟩
    change (Nat.sqrt (94 * (6 * (21505 + (k-21505)))^2 + 1))^2 ≠ (94 * (6 * (21505 + (k-21505)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 21696
  · skip
    have he : 21601 + (k - 21601) = k := by omega
    have hh := checkedBlock21601 ⟨k-21601, by omega⟩
    change (Nat.sqrt (94 * (6 * (21601 + (k-21601)))^2 + 1))^2 ≠ (94 * (6 * (21601 + (k-21601)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 21792
  · skip
    have he : 21697 + (k - 21697) = k := by omega
    have hh := checkedBlock21697 ⟨k-21697, by omega⟩
    change (Nat.sqrt (94 * (6 * (21697 + (k-21697)))^2 + 1))^2 ≠ (94 * (6 * (21697 + (k-21697)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 21888
  · skip
    have he : 21793 + (k - 21793) = k := by omega
    have hh := checkedBlock21793 ⟨k-21793, by omega⟩
    change (Nat.sqrt (94 * (6 * (21793 + (k-21793)))^2 + 1))^2 ≠ (94 * (6 * (21793 + (k-21793)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 21984
  · skip
    have he : 21889 + (k - 21889) = k := by omega
    have hh := checkedBlock21889 ⟨k-21889, by omega⟩
    change (Nat.sqrt (94 * (6 * (21889 + (k-21889)))^2 + 1))^2 ≠ (94 * (6 * (21889 + (k-21889)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 21985 + (k - 21985) = k := by omega
  have hh := checkedBlock21985 ⟨k-21985, by omega⟩
  change (Nat.sqrt (94 * (6 * (21985 + (k-21985)))^2 + 1))^2 ≠ (94 * (6 * (21985 + (k-21985)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk22081 (k : ℕ) (hl : 22081 ≤ k) (hu : k ≤ 23040) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 22176
  · skip
    have he : 22081 + (k - 22081) = k := by omega
    have hh := checkedBlock22081 ⟨k-22081, by omega⟩
    change (Nat.sqrt (94 * (6 * (22081 + (k-22081)))^2 + 1))^2 ≠ (94 * (6 * (22081 + (k-22081)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 22272
  · skip
    have he : 22177 + (k - 22177) = k := by omega
    have hh := checkedBlock22177 ⟨k-22177, by omega⟩
    change (Nat.sqrt (94 * (6 * (22177 + (k-22177)))^2 + 1))^2 ≠ (94 * (6 * (22177 + (k-22177)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 22368
  · skip
    have he : 22273 + (k - 22273) = k := by omega
    have hh := checkedBlock22273 ⟨k-22273, by omega⟩
    change (Nat.sqrt (94 * (6 * (22273 + (k-22273)))^2 + 1))^2 ≠ (94 * (6 * (22273 + (k-22273)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 22464
  · skip
    have he : 22369 + (k - 22369) = k := by omega
    have hh := checkedBlock22369 ⟨k-22369, by omega⟩
    change (Nat.sqrt (94 * (6 * (22369 + (k-22369)))^2 + 1))^2 ≠ (94 * (6 * (22369 + (k-22369)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 22560
  · skip
    have he : 22465 + (k - 22465) = k := by omega
    have hh := checkedBlock22465 ⟨k-22465, by omega⟩
    change (Nat.sqrt (94 * (6 * (22465 + (k-22465)))^2 + 1))^2 ≠ (94 * (6 * (22465 + (k-22465)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 22656
  · skip
    have he : 22561 + (k - 22561) = k := by omega
    have hh := checkedBlock22561 ⟨k-22561, by omega⟩
    change (Nat.sqrt (94 * (6 * (22561 + (k-22561)))^2 + 1))^2 ≠ (94 * (6 * (22561 + (k-22561)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 22752
  · skip
    have he : 22657 + (k - 22657) = k := by omega
    have hh := checkedBlock22657 ⟨k-22657, by omega⟩
    change (Nat.sqrt (94 * (6 * (22657 + (k-22657)))^2 + 1))^2 ≠ (94 * (6 * (22657 + (k-22657)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 22848
  · skip
    have he : 22753 + (k - 22753) = k := by omega
    have hh := checkedBlock22753 ⟨k-22753, by omega⟩
    change (Nat.sqrt (94 * (6 * (22753 + (k-22753)))^2 + 1))^2 ≠ (94 * (6 * (22753 + (k-22753)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 22944
  · skip
    have he : 22849 + (k - 22849) = k := by omega
    have hh := checkedBlock22849 ⟨k-22849, by omega⟩
    change (Nat.sqrt (94 * (6 * (22849 + (k-22849)))^2 + 1))^2 ≠ (94 * (6 * (22849 + (k-22849)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 22945 + (k - 22945) = k := by omega
  have hh := checkedBlock22945 ⟨k-22945, by omega⟩
  change (Nat.sqrt (94 * (6 * (22945 + (k-22945)))^2 + 1))^2 ≠ (94 * (6 * (22945 + (k-22945)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk23041 (k : ℕ) (hl : 23041 ≤ k) (hu : k ≤ 24000) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 23136
  · skip
    have he : 23041 + (k - 23041) = k := by omega
    have hh := checkedBlock23041 ⟨k-23041, by omega⟩
    change (Nat.sqrt (94 * (6 * (23041 + (k-23041)))^2 + 1))^2 ≠ (94 * (6 * (23041 + (k-23041)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 23232
  · skip
    have he : 23137 + (k - 23137) = k := by omega
    have hh := checkedBlock23137 ⟨k-23137, by omega⟩
    change (Nat.sqrt (94 * (6 * (23137 + (k-23137)))^2 + 1))^2 ≠ (94 * (6 * (23137 + (k-23137)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 23328
  · skip
    have he : 23233 + (k - 23233) = k := by omega
    have hh := checkedBlock23233 ⟨k-23233, by omega⟩
    change (Nat.sqrt (94 * (6 * (23233 + (k-23233)))^2 + 1))^2 ≠ (94 * (6 * (23233 + (k-23233)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 23424
  · skip
    have he : 23329 + (k - 23329) = k := by omega
    have hh := checkedBlock23329 ⟨k-23329, by omega⟩
    change (Nat.sqrt (94 * (6 * (23329 + (k-23329)))^2 + 1))^2 ≠ (94 * (6 * (23329 + (k-23329)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 23520
  · skip
    have he : 23425 + (k - 23425) = k := by omega
    have hh := checkedBlock23425 ⟨k-23425, by omega⟩
    change (Nat.sqrt (94 * (6 * (23425 + (k-23425)))^2 + 1))^2 ≠ (94 * (6 * (23425 + (k-23425)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 23616
  · skip
    have he : 23521 + (k - 23521) = k := by omega
    have hh := checkedBlock23521 ⟨k-23521, by omega⟩
    change (Nat.sqrt (94 * (6 * (23521 + (k-23521)))^2 + 1))^2 ≠ (94 * (6 * (23521 + (k-23521)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 23712
  · skip
    have he : 23617 + (k - 23617) = k := by omega
    have hh := checkedBlock23617 ⟨k-23617, by omega⟩
    change (Nat.sqrt (94 * (6 * (23617 + (k-23617)))^2 + 1))^2 ≠ (94 * (6 * (23617 + (k-23617)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 23808
  · skip
    have he : 23713 + (k - 23713) = k := by omega
    have hh := checkedBlock23713 ⟨k-23713, by omega⟩
    change (Nat.sqrt (94 * (6 * (23713 + (k-23713)))^2 + 1))^2 ≠ (94 * (6 * (23713 + (k-23713)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 23904
  · skip
    have he : 23809 + (k - 23809) = k := by omega
    have hh := checkedBlock23809 ⟨k-23809, by omega⟩
    change (Nat.sqrt (94 * (6 * (23809 + (k-23809)))^2 + 1))^2 ≠ (94 * (6 * (23809 + (k-23809)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 23905 + (k - 23905) = k := by omega
  have hh := checkedBlock23905 ⟨k-23905, by omega⟩
  change (Nat.sqrt (94 * (6 * (23905 + (k-23905)))^2 + 1))^2 ≠ (94 * (6 * (23905 + (k-23905)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk24001 (k : ℕ) (hl : 24001 ≤ k) (hu : k ≤ 24960) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 24096
  · skip
    have he : 24001 + (k - 24001) = k := by omega
    have hh := checkedBlock24001 ⟨k-24001, by omega⟩
    change (Nat.sqrt (94 * (6 * (24001 + (k-24001)))^2 + 1))^2 ≠ (94 * (6 * (24001 + (k-24001)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 24192
  · skip
    have he : 24097 + (k - 24097) = k := by omega
    have hh := checkedBlock24097 ⟨k-24097, by omega⟩
    change (Nat.sqrt (94 * (6 * (24097 + (k-24097)))^2 + 1))^2 ≠ (94 * (6 * (24097 + (k-24097)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 24288
  · skip
    have he : 24193 + (k - 24193) = k := by omega
    have hh := checkedBlock24193 ⟨k-24193, by omega⟩
    change (Nat.sqrt (94 * (6 * (24193 + (k-24193)))^2 + 1))^2 ≠ (94 * (6 * (24193 + (k-24193)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 24384
  · skip
    have he : 24289 + (k - 24289) = k := by omega
    have hh := checkedBlock24289 ⟨k-24289, by omega⟩
    change (Nat.sqrt (94 * (6 * (24289 + (k-24289)))^2 + 1))^2 ≠ (94 * (6 * (24289 + (k-24289)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 24480
  · skip
    have he : 24385 + (k - 24385) = k := by omega
    have hh := checkedBlock24385 ⟨k-24385, by omega⟩
    change (Nat.sqrt (94 * (6 * (24385 + (k-24385)))^2 + 1))^2 ≠ (94 * (6 * (24385 + (k-24385)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 24576
  · skip
    have he : 24481 + (k - 24481) = k := by omega
    have hh := checkedBlock24481 ⟨k-24481, by omega⟩
    change (Nat.sqrt (94 * (6 * (24481 + (k-24481)))^2 + 1))^2 ≠ (94 * (6 * (24481 + (k-24481)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 24672
  · skip
    have he : 24577 + (k - 24577) = k := by omega
    have hh := checkedBlock24577 ⟨k-24577, by omega⟩
    change (Nat.sqrt (94 * (6 * (24577 + (k-24577)))^2 + 1))^2 ≠ (94 * (6 * (24577 + (k-24577)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 24768
  · skip
    have he : 24673 + (k - 24673) = k := by omega
    have hh := checkedBlock24673 ⟨k-24673, by omega⟩
    change (Nat.sqrt (94 * (6 * (24673 + (k-24673)))^2 + 1))^2 ≠ (94 * (6 * (24673 + (k-24673)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 24864
  · skip
    have he : 24769 + (k - 24769) = k := by omega
    have hh := checkedBlock24769 ⟨k-24769, by omega⟩
    change (Nat.sqrt (94 * (6 * (24769 + (k-24769)))^2 + 1))^2 ≠ (94 * (6 * (24769 + (k-24769)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 24865 + (k - 24865) = k := by omega
  have hh := checkedBlock24865 ⟨k-24865, by omega⟩
  change (Nat.sqrt (94 * (6 * (24865 + (k-24865)))^2 + 1))^2 ≠ (94 * (6 * (24865 + (k-24865)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk24961 (k : ℕ) (hl : 24961 ≤ k) (hu : k ≤ 25920) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 25056
  · skip
    have he : 24961 + (k - 24961) = k := by omega
    have hh := checkedBlock24961 ⟨k-24961, by omega⟩
    change (Nat.sqrt (94 * (6 * (24961 + (k-24961)))^2 + 1))^2 ≠ (94 * (6 * (24961 + (k-24961)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 25152
  · skip
    have he : 25057 + (k - 25057) = k := by omega
    have hh := checkedBlock25057 ⟨k-25057, by omega⟩
    change (Nat.sqrt (94 * (6 * (25057 + (k-25057)))^2 + 1))^2 ≠ (94 * (6 * (25057 + (k-25057)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 25248
  · skip
    have he : 25153 + (k - 25153) = k := by omega
    have hh := checkedBlock25153 ⟨k-25153, by omega⟩
    change (Nat.sqrt (94 * (6 * (25153 + (k-25153)))^2 + 1))^2 ≠ (94 * (6 * (25153 + (k-25153)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 25344
  · skip
    have he : 25249 + (k - 25249) = k := by omega
    have hh := checkedBlock25249 ⟨k-25249, by omega⟩
    change (Nat.sqrt (94 * (6 * (25249 + (k-25249)))^2 + 1))^2 ≠ (94 * (6 * (25249 + (k-25249)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 25440
  · skip
    have he : 25345 + (k - 25345) = k := by omega
    have hh := checkedBlock25345 ⟨k-25345, by omega⟩
    change (Nat.sqrt (94 * (6 * (25345 + (k-25345)))^2 + 1))^2 ≠ (94 * (6 * (25345 + (k-25345)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 25536
  · skip
    have he : 25441 + (k - 25441) = k := by omega
    have hh := checkedBlock25441 ⟨k-25441, by omega⟩
    change (Nat.sqrt (94 * (6 * (25441 + (k-25441)))^2 + 1))^2 ≠ (94 * (6 * (25441 + (k-25441)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 25632
  · skip
    have he : 25537 + (k - 25537) = k := by omega
    have hh := checkedBlock25537 ⟨k-25537, by omega⟩
    change (Nat.sqrt (94 * (6 * (25537 + (k-25537)))^2 + 1))^2 ≠ (94 * (6 * (25537 + (k-25537)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 25728
  · skip
    have he : 25633 + (k - 25633) = k := by omega
    have hh := checkedBlock25633 ⟨k-25633, by omega⟩
    change (Nat.sqrt (94 * (6 * (25633 + (k-25633)))^2 + 1))^2 ≠ (94 * (6 * (25633 + (k-25633)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 25824
  · skip
    have he : 25729 + (k - 25729) = k := by omega
    have hh := checkedBlock25729 ⟨k-25729, by omega⟩
    change (Nat.sqrt (94 * (6 * (25729 + (k-25729)))^2 + 1))^2 ≠ (94 * (6 * (25729 + (k-25729)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 25825 + (k - 25825) = k := by omega
  have hh := checkedBlock25825 ⟨k-25825, by omega⟩
  change (Nat.sqrt (94 * (6 * (25825 + (k-25825)))^2 + 1))^2 ≠ (94 * (6 * (25825 + (k-25825)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk25921 (k : ℕ) (hl : 25921 ≤ k) (hu : k ≤ 26880) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 26016
  · skip
    have he : 25921 + (k - 25921) = k := by omega
    have hh := checkedBlock25921 ⟨k-25921, by omega⟩
    change (Nat.sqrt (94 * (6 * (25921 + (k-25921)))^2 + 1))^2 ≠ (94 * (6 * (25921 + (k-25921)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 26112
  · skip
    have he : 26017 + (k - 26017) = k := by omega
    have hh := checkedBlock26017 ⟨k-26017, by omega⟩
    change (Nat.sqrt (94 * (6 * (26017 + (k-26017)))^2 + 1))^2 ≠ (94 * (6 * (26017 + (k-26017)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 26208
  · skip
    have he : 26113 + (k - 26113) = k := by omega
    have hh := checkedBlock26113 ⟨k-26113, by omega⟩
    change (Nat.sqrt (94 * (6 * (26113 + (k-26113)))^2 + 1))^2 ≠ (94 * (6 * (26113 + (k-26113)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 26304
  · skip
    have he : 26209 + (k - 26209) = k := by omega
    have hh := checkedBlock26209 ⟨k-26209, by omega⟩
    change (Nat.sqrt (94 * (6 * (26209 + (k-26209)))^2 + 1))^2 ≠ (94 * (6 * (26209 + (k-26209)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 26400
  · skip
    have he : 26305 + (k - 26305) = k := by omega
    have hh := checkedBlock26305 ⟨k-26305, by omega⟩
    change (Nat.sqrt (94 * (6 * (26305 + (k-26305)))^2 + 1))^2 ≠ (94 * (6 * (26305 + (k-26305)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 26496
  · skip
    have he : 26401 + (k - 26401) = k := by omega
    have hh := checkedBlock26401 ⟨k-26401, by omega⟩
    change (Nat.sqrt (94 * (6 * (26401 + (k-26401)))^2 + 1))^2 ≠ (94 * (6 * (26401 + (k-26401)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 26592
  · skip
    have he : 26497 + (k - 26497) = k := by omega
    have hh := checkedBlock26497 ⟨k-26497, by omega⟩
    change (Nat.sqrt (94 * (6 * (26497 + (k-26497)))^2 + 1))^2 ≠ (94 * (6 * (26497 + (k-26497)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 26688
  · skip
    have he : 26593 + (k - 26593) = k := by omega
    have hh := checkedBlock26593 ⟨k-26593, by omega⟩
    change (Nat.sqrt (94 * (6 * (26593 + (k-26593)))^2 + 1))^2 ≠ (94 * (6 * (26593 + (k-26593)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 26784
  · skip
    have he : 26689 + (k - 26689) = k := by omega
    have hh := checkedBlock26689 ⟨k-26689, by omega⟩
    change (Nat.sqrt (94 * (6 * (26689 + (k-26689)))^2 + 1))^2 ≠ (94 * (6 * (26689 + (k-26689)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 26785 + (k - 26785) = k := by omega
  have hh := checkedBlock26785 ⟨k-26785, by omega⟩
  change (Nat.sqrt (94 * (6 * (26785 + (k-26785)))^2 + 1))^2 ≠ (94 * (6 * (26785 + (k-26785)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk26881 (k : ℕ) (hl : 26881 ≤ k) (hu : k ≤ 27840) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 26976
  · skip
    have he : 26881 + (k - 26881) = k := by omega
    have hh := checkedBlock26881 ⟨k-26881, by omega⟩
    change (Nat.sqrt (94 * (6 * (26881 + (k-26881)))^2 + 1))^2 ≠ (94 * (6 * (26881 + (k-26881)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 27072
  · skip
    have he : 26977 + (k - 26977) = k := by omega
    have hh := checkedBlock26977 ⟨k-26977, by omega⟩
    change (Nat.sqrt (94 * (6 * (26977 + (k-26977)))^2 + 1))^2 ≠ (94 * (6 * (26977 + (k-26977)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 27168
  · skip
    have he : 27073 + (k - 27073) = k := by omega
    have hh := checkedBlock27073 ⟨k-27073, by omega⟩
    change (Nat.sqrt (94 * (6 * (27073 + (k-27073)))^2 + 1))^2 ≠ (94 * (6 * (27073 + (k-27073)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 27264
  · skip
    have he : 27169 + (k - 27169) = k := by omega
    have hh := checkedBlock27169 ⟨k-27169, by omega⟩
    change (Nat.sqrt (94 * (6 * (27169 + (k-27169)))^2 + 1))^2 ≠ (94 * (6 * (27169 + (k-27169)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 27360
  · skip
    have he : 27265 + (k - 27265) = k := by omega
    have hh := checkedBlock27265 ⟨k-27265, by omega⟩
    change (Nat.sqrt (94 * (6 * (27265 + (k-27265)))^2 + 1))^2 ≠ (94 * (6 * (27265 + (k-27265)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 27456
  · skip
    have he : 27361 + (k - 27361) = k := by omega
    have hh := checkedBlock27361 ⟨k-27361, by omega⟩
    change (Nat.sqrt (94 * (6 * (27361 + (k-27361)))^2 + 1))^2 ≠ (94 * (6 * (27361 + (k-27361)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 27552
  · skip
    have he : 27457 + (k - 27457) = k := by omega
    have hh := checkedBlock27457 ⟨k-27457, by omega⟩
    change (Nat.sqrt (94 * (6 * (27457 + (k-27457)))^2 + 1))^2 ≠ (94 * (6 * (27457 + (k-27457)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 27648
  · skip
    have he : 27553 + (k - 27553) = k := by omega
    have hh := checkedBlock27553 ⟨k-27553, by omega⟩
    change (Nat.sqrt (94 * (6 * (27553 + (k-27553)))^2 + 1))^2 ≠ (94 * (6 * (27553 + (k-27553)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 27744
  · skip
    have he : 27649 + (k - 27649) = k := by omega
    have hh := checkedBlock27649 ⟨k-27649, by omega⟩
    change (Nat.sqrt (94 * (6 * (27649 + (k-27649)))^2 + 1))^2 ≠ (94 * (6 * (27649 + (k-27649)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 27745 + (k - 27745) = k := by omega
  have hh := checkedBlock27745 ⟨k-27745, by omega⟩
  change (Nat.sqrt (94 * (6 * (27745 + (k-27745)))^2 + 1))^2 ≠ (94 * (6 * (27745 + (k-27745)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk27841 (k : ℕ) (hl : 27841 ≤ k) (hu : k ≤ 28800) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 27936
  · skip
    have he : 27841 + (k - 27841) = k := by omega
    have hh := checkedBlock27841 ⟨k-27841, by omega⟩
    change (Nat.sqrt (94 * (6 * (27841 + (k-27841)))^2 + 1))^2 ≠ (94 * (6 * (27841 + (k-27841)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 28032
  · skip
    have he : 27937 + (k - 27937) = k := by omega
    have hh := checkedBlock27937 ⟨k-27937, by omega⟩
    change (Nat.sqrt (94 * (6 * (27937 + (k-27937)))^2 + 1))^2 ≠ (94 * (6 * (27937 + (k-27937)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 28128
  · skip
    have he : 28033 + (k - 28033) = k := by omega
    have hh := checkedBlock28033 ⟨k-28033, by omega⟩
    change (Nat.sqrt (94 * (6 * (28033 + (k-28033)))^2 + 1))^2 ≠ (94 * (6 * (28033 + (k-28033)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 28224
  · skip
    have he : 28129 + (k - 28129) = k := by omega
    have hh := checkedBlock28129 ⟨k-28129, by omega⟩
    change (Nat.sqrt (94 * (6 * (28129 + (k-28129)))^2 + 1))^2 ≠ (94 * (6 * (28129 + (k-28129)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 28320
  · skip
    have he : 28225 + (k - 28225) = k := by omega
    have hh := checkedBlock28225 ⟨k-28225, by omega⟩
    change (Nat.sqrt (94 * (6 * (28225 + (k-28225)))^2 + 1))^2 ≠ (94 * (6 * (28225 + (k-28225)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 28416
  · skip
    have he : 28321 + (k - 28321) = k := by omega
    have hh := checkedBlock28321 ⟨k-28321, by omega⟩
    change (Nat.sqrt (94 * (6 * (28321 + (k-28321)))^2 + 1))^2 ≠ (94 * (6 * (28321 + (k-28321)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 28512
  · skip
    have he : 28417 + (k - 28417) = k := by omega
    have hh := checkedBlock28417 ⟨k-28417, by omega⟩
    change (Nat.sqrt (94 * (6 * (28417 + (k-28417)))^2 + 1))^2 ≠ (94 * (6 * (28417 + (k-28417)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 28608
  · skip
    have he : 28513 + (k - 28513) = k := by omega
    have hh := checkedBlock28513 ⟨k-28513, by omega⟩
    change (Nat.sqrt (94 * (6 * (28513 + (k-28513)))^2 + 1))^2 ≠ (94 * (6 * (28513 + (k-28513)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 28704
  · skip
    have he : 28609 + (k - 28609) = k := by omega
    have hh := checkedBlock28609 ⟨k-28609, by omega⟩
    change (Nat.sqrt (94 * (6 * (28609 + (k-28609)))^2 + 1))^2 ≠ (94 * (6 * (28609 + (k-28609)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 28705 + (k - 28705) = k := by omega
  have hh := checkedBlock28705 ⟨k-28705, by omega⟩
  change (Nat.sqrt (94 * (6 * (28705 + (k-28705)))^2 + 1))^2 ≠ (94 * (6 * (28705 + (k-28705)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk28801 (k : ℕ) (hl : 28801 ≤ k) (hu : k ≤ 29760) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 28896
  · skip
    have he : 28801 + (k - 28801) = k := by omega
    have hh := checkedBlock28801 ⟨k-28801, by omega⟩
    change (Nat.sqrt (94 * (6 * (28801 + (k-28801)))^2 + 1))^2 ≠ (94 * (6 * (28801 + (k-28801)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 28992
  · skip
    have he : 28897 + (k - 28897) = k := by omega
    have hh := checkedBlock28897 ⟨k-28897, by omega⟩
    change (Nat.sqrt (94 * (6 * (28897 + (k-28897)))^2 + 1))^2 ≠ (94 * (6 * (28897 + (k-28897)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 29088
  · skip
    have he : 28993 + (k - 28993) = k := by omega
    have hh := checkedBlock28993 ⟨k-28993, by omega⟩
    change (Nat.sqrt (94 * (6 * (28993 + (k-28993)))^2 + 1))^2 ≠ (94 * (6 * (28993 + (k-28993)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 29184
  · skip
    have he : 29089 + (k - 29089) = k := by omega
    have hh := checkedBlock29089 ⟨k-29089, by omega⟩
    change (Nat.sqrt (94 * (6 * (29089 + (k-29089)))^2 + 1))^2 ≠ (94 * (6 * (29089 + (k-29089)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 29280
  · skip
    have he : 29185 + (k - 29185) = k := by omega
    have hh := checkedBlock29185 ⟨k-29185, by omega⟩
    change (Nat.sqrt (94 * (6 * (29185 + (k-29185)))^2 + 1))^2 ≠ (94 * (6 * (29185 + (k-29185)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 29376
  · skip
    have he : 29281 + (k - 29281) = k := by omega
    have hh := checkedBlock29281 ⟨k-29281, by omega⟩
    change (Nat.sqrt (94 * (6 * (29281 + (k-29281)))^2 + 1))^2 ≠ (94 * (6 * (29281 + (k-29281)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 29472
  · skip
    have he : 29377 + (k - 29377) = k := by omega
    have hh := checkedBlock29377 ⟨k-29377, by omega⟩
    change (Nat.sqrt (94 * (6 * (29377 + (k-29377)))^2 + 1))^2 ≠ (94 * (6 * (29377 + (k-29377)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 29568
  · skip
    have he : 29473 + (k - 29473) = k := by omega
    have hh := checkedBlock29473 ⟨k-29473, by omega⟩
    change (Nat.sqrt (94 * (6 * (29473 + (k-29473)))^2 + 1))^2 ≠ (94 * (6 * (29473 + (k-29473)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 29664
  · skip
    have he : 29569 + (k - 29569) = k := by omega
    have hh := checkedBlock29569 ⟨k-29569, by omega⟩
    change (Nat.sqrt (94 * (6 * (29569 + (k-29569)))^2 + 1))^2 ≠ (94 * (6 * (29569 + (k-29569)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 29665 + (k - 29665) = k := by omega
  have hh := checkedBlock29665 ⟨k-29665, by omega⟩
  change (Nat.sqrt (94 * (6 * (29665 + (k-29665)))^2 + 1))^2 ≠ (94 * (6 * (29665 + (k-29665)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk29761 (k : ℕ) (hl : 29761 ≤ k) (hu : k ≤ 30720) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 29856
  · skip
    have he : 29761 + (k - 29761) = k := by omega
    have hh := checkedBlock29761 ⟨k-29761, by omega⟩
    change (Nat.sqrt (94 * (6 * (29761 + (k-29761)))^2 + 1))^2 ≠ (94 * (6 * (29761 + (k-29761)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 29952
  · skip
    have he : 29857 + (k - 29857) = k := by omega
    have hh := checkedBlock29857 ⟨k-29857, by omega⟩
    change (Nat.sqrt (94 * (6 * (29857 + (k-29857)))^2 + 1))^2 ≠ (94 * (6 * (29857 + (k-29857)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 30048
  · skip
    have he : 29953 + (k - 29953) = k := by omega
    have hh := checkedBlock29953 ⟨k-29953, by omega⟩
    change (Nat.sqrt (94 * (6 * (29953 + (k-29953)))^2 + 1))^2 ≠ (94 * (6 * (29953 + (k-29953)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 30144
  · skip
    have he : 30049 + (k - 30049) = k := by omega
    have hh := checkedBlock30049 ⟨k-30049, by omega⟩
    change (Nat.sqrt (94 * (6 * (30049 + (k-30049)))^2 + 1))^2 ≠ (94 * (6 * (30049 + (k-30049)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 30240
  · skip
    have he : 30145 + (k - 30145) = k := by omega
    have hh := checkedBlock30145 ⟨k-30145, by omega⟩
    change (Nat.sqrt (94 * (6 * (30145 + (k-30145)))^2 + 1))^2 ≠ (94 * (6 * (30145 + (k-30145)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 30336
  · skip
    have he : 30241 + (k - 30241) = k := by omega
    have hh := checkedBlock30241 ⟨k-30241, by omega⟩
    change (Nat.sqrt (94 * (6 * (30241 + (k-30241)))^2 + 1))^2 ≠ (94 * (6 * (30241 + (k-30241)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 30432
  · skip
    have he : 30337 + (k - 30337) = k := by omega
    have hh := checkedBlock30337 ⟨k-30337, by omega⟩
    change (Nat.sqrt (94 * (6 * (30337 + (k-30337)))^2 + 1))^2 ≠ (94 * (6 * (30337 + (k-30337)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 30528
  · skip
    have he : 30433 + (k - 30433) = k := by omega
    have hh := checkedBlock30433 ⟨k-30433, by omega⟩
    change (Nat.sqrt (94 * (6 * (30433 + (k-30433)))^2 + 1))^2 ≠ (94 * (6 * (30433 + (k-30433)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 30624
  · skip
    have he : 30529 + (k - 30529) = k := by omega
    have hh := checkedBlock30529 ⟨k-30529, by omega⟩
    change (Nat.sqrt (94 * (6 * (30529 + (k-30529)))^2 + 1))^2 ≠ (94 * (6 * (30529 + (k-30529)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 30625 + (k - 30625) = k := by omega
  have hh := checkedBlock30625 ⟨k-30625, by omega⟩
  change (Nat.sqrt (94 * (6 * (30625 + (k-30625)))^2 + 1))^2 ≠ (94 * (6 * (30625 + (k-30625)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk30721 (k : ℕ) (hl : 30721 ≤ k) (hu : k ≤ 31680) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 30816
  · skip
    have he : 30721 + (k - 30721) = k := by omega
    have hh := checkedBlock30721 ⟨k-30721, by omega⟩
    change (Nat.sqrt (94 * (6 * (30721 + (k-30721)))^2 + 1))^2 ≠ (94 * (6 * (30721 + (k-30721)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 30912
  · skip
    have he : 30817 + (k - 30817) = k := by omega
    have hh := checkedBlock30817 ⟨k-30817, by omega⟩
    change (Nat.sqrt (94 * (6 * (30817 + (k-30817)))^2 + 1))^2 ≠ (94 * (6 * (30817 + (k-30817)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 31008
  · skip
    have he : 30913 + (k - 30913) = k := by omega
    have hh := checkedBlock30913 ⟨k-30913, by omega⟩
    change (Nat.sqrt (94 * (6 * (30913 + (k-30913)))^2 + 1))^2 ≠ (94 * (6 * (30913 + (k-30913)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 31104
  · skip
    have he : 31009 + (k - 31009) = k := by omega
    have hh := checkedBlock31009 ⟨k-31009, by omega⟩
    change (Nat.sqrt (94 * (6 * (31009 + (k-31009)))^2 + 1))^2 ≠ (94 * (6 * (31009 + (k-31009)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 31200
  · skip
    have he : 31105 + (k - 31105) = k := by omega
    have hh := checkedBlock31105 ⟨k-31105, by omega⟩
    change (Nat.sqrt (94 * (6 * (31105 + (k-31105)))^2 + 1))^2 ≠ (94 * (6 * (31105 + (k-31105)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 31296
  · skip
    have he : 31201 + (k - 31201) = k := by omega
    have hh := checkedBlock31201 ⟨k-31201, by omega⟩
    change (Nat.sqrt (94 * (6 * (31201 + (k-31201)))^2 + 1))^2 ≠ (94 * (6 * (31201 + (k-31201)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 31392
  · skip
    have he : 31297 + (k - 31297) = k := by omega
    have hh := checkedBlock31297 ⟨k-31297, by omega⟩
    change (Nat.sqrt (94 * (6 * (31297 + (k-31297)))^2 + 1))^2 ≠ (94 * (6 * (31297 + (k-31297)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 31488
  · skip
    have he : 31393 + (k - 31393) = k := by omega
    have hh := checkedBlock31393 ⟨k-31393, by omega⟩
    change (Nat.sqrt (94 * (6 * (31393 + (k-31393)))^2 + 1))^2 ≠ (94 * (6 * (31393 + (k-31393)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 31584
  · skip
    have he : 31489 + (k - 31489) = k := by omega
    have hh := checkedBlock31489 ⟨k-31489, by omega⟩
    change (Nat.sqrt (94 * (6 * (31489 + (k-31489)))^2 + 1))^2 ≠ (94 * (6 * (31489 + (k-31489)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 31585 + (k - 31585) = k := by omega
  have hh := checkedBlock31585 ⟨k-31585, by omega⟩
  change (Nat.sqrt (94 * (6 * (31585 + (k-31585)))^2 + 1))^2 ≠ (94 * (6 * (31585 + (k-31585)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk31681 (k : ℕ) (hl : 31681 ≤ k) (hu : k ≤ 32640) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 31776
  · skip
    have he : 31681 + (k - 31681) = k := by omega
    have hh := checkedBlock31681 ⟨k-31681, by omega⟩
    change (Nat.sqrt (94 * (6 * (31681 + (k-31681)))^2 + 1))^2 ≠ (94 * (6 * (31681 + (k-31681)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 31872
  · skip
    have he : 31777 + (k - 31777) = k := by omega
    have hh := checkedBlock31777 ⟨k-31777, by omega⟩
    change (Nat.sqrt (94 * (6 * (31777 + (k-31777)))^2 + 1))^2 ≠ (94 * (6 * (31777 + (k-31777)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 31968
  · skip
    have he : 31873 + (k - 31873) = k := by omega
    have hh := checkedBlock31873 ⟨k-31873, by omega⟩
    change (Nat.sqrt (94 * (6 * (31873 + (k-31873)))^2 + 1))^2 ≠ (94 * (6 * (31873 + (k-31873)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 32064
  · skip
    have he : 31969 + (k - 31969) = k := by omega
    have hh := checkedBlock31969 ⟨k-31969, by omega⟩
    change (Nat.sqrt (94 * (6 * (31969 + (k-31969)))^2 + 1))^2 ≠ (94 * (6 * (31969 + (k-31969)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 32160
  · skip
    have he : 32065 + (k - 32065) = k := by omega
    have hh := checkedBlock32065 ⟨k-32065, by omega⟩
    change (Nat.sqrt (94 * (6 * (32065 + (k-32065)))^2 + 1))^2 ≠ (94 * (6 * (32065 + (k-32065)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 32256
  · skip
    have he : 32161 + (k - 32161) = k := by omega
    have hh := checkedBlock32161 ⟨k-32161, by omega⟩
    change (Nat.sqrt (94 * (6 * (32161 + (k-32161)))^2 + 1))^2 ≠ (94 * (6 * (32161 + (k-32161)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 32352
  · skip
    have he : 32257 + (k - 32257) = k := by omega
    have hh := checkedBlock32257 ⟨k-32257, by omega⟩
    change (Nat.sqrt (94 * (6 * (32257 + (k-32257)))^2 + 1))^2 ≠ (94 * (6 * (32257 + (k-32257)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 32448
  · skip
    have he : 32353 + (k - 32353) = k := by omega
    have hh := checkedBlock32353 ⟨k-32353, by omega⟩
    change (Nat.sqrt (94 * (6 * (32353 + (k-32353)))^2 + 1))^2 ≠ (94 * (6 * (32353 + (k-32353)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 32544
  · skip
    have he : 32449 + (k - 32449) = k := by omega
    have hh := checkedBlock32449 ⟨k-32449, by omega⟩
    change (Nat.sqrt (94 * (6 * (32449 + (k-32449)))^2 + 1))^2 ≠ (94 * (6 * (32449 + (k-32449)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 32545 + (k - 32545) = k := by omega
  have hh := checkedBlock32545 ⟨k-32545, by omega⟩
  change (Nat.sqrt (94 * (6 * (32545 + (k-32545)))^2 + 1))^2 ≠ (94 * (6 * (32545 + (k-32545)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk32641 (k : ℕ) (hl : 32641 ≤ k) (hu : k ≤ 33600) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 32736
  · skip
    have he : 32641 + (k - 32641) = k := by omega
    have hh := checkedBlock32641 ⟨k-32641, by omega⟩
    change (Nat.sqrt (94 * (6 * (32641 + (k-32641)))^2 + 1))^2 ≠ (94 * (6 * (32641 + (k-32641)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 32832
  · skip
    have he : 32737 + (k - 32737) = k := by omega
    have hh := checkedBlock32737 ⟨k-32737, by omega⟩
    change (Nat.sqrt (94 * (6 * (32737 + (k-32737)))^2 + 1))^2 ≠ (94 * (6 * (32737 + (k-32737)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 32928
  · skip
    have he : 32833 + (k - 32833) = k := by omega
    have hh := checkedBlock32833 ⟨k-32833, by omega⟩
    change (Nat.sqrt (94 * (6 * (32833 + (k-32833)))^2 + 1))^2 ≠ (94 * (6 * (32833 + (k-32833)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 33024
  · skip
    have he : 32929 + (k - 32929) = k := by omega
    have hh := checkedBlock32929 ⟨k-32929, by omega⟩
    change (Nat.sqrt (94 * (6 * (32929 + (k-32929)))^2 + 1))^2 ≠ (94 * (6 * (32929 + (k-32929)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 33120
  · skip
    have he : 33025 + (k - 33025) = k := by omega
    have hh := checkedBlock33025 ⟨k-33025, by omega⟩
    change (Nat.sqrt (94 * (6 * (33025 + (k-33025)))^2 + 1))^2 ≠ (94 * (6 * (33025 + (k-33025)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 33216
  · skip
    have he : 33121 + (k - 33121) = k := by omega
    have hh := checkedBlock33121 ⟨k-33121, by omega⟩
    change (Nat.sqrt (94 * (6 * (33121 + (k-33121)))^2 + 1))^2 ≠ (94 * (6 * (33121 + (k-33121)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 33312
  · skip
    have he : 33217 + (k - 33217) = k := by omega
    have hh := checkedBlock33217 ⟨k-33217, by omega⟩
    change (Nat.sqrt (94 * (6 * (33217 + (k-33217)))^2 + 1))^2 ≠ (94 * (6 * (33217 + (k-33217)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 33408
  · skip
    have he : 33313 + (k - 33313) = k := by omega
    have hh := checkedBlock33313 ⟨k-33313, by omega⟩
    change (Nat.sqrt (94 * (6 * (33313 + (k-33313)))^2 + 1))^2 ≠ (94 * (6 * (33313 + (k-33313)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 33504
  · skip
    have he : 33409 + (k - 33409) = k := by omega
    have hh := checkedBlock33409 ⟨k-33409, by omega⟩
    change (Nat.sqrt (94 * (6 * (33409 + (k-33409)))^2 + 1))^2 ≠ (94 * (6 * (33409 + (k-33409)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 33505 + (k - 33505) = k := by omega
  have hh := checkedBlock33505 ⟨k-33505, by omega⟩
  change (Nat.sqrt (94 * (6 * (33505 + (k-33505)))^2 + 1))^2 ≠ (94 * (6 * (33505 + (k-33505)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk33601 (k : ℕ) (hl : 33601 ≤ k) (hu : k ≤ 34560) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 33696
  · skip
    have he : 33601 + (k - 33601) = k := by omega
    have hh := checkedBlock33601 ⟨k-33601, by omega⟩
    change (Nat.sqrt (94 * (6 * (33601 + (k-33601)))^2 + 1))^2 ≠ (94 * (6 * (33601 + (k-33601)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 33792
  · skip
    have he : 33697 + (k - 33697) = k := by omega
    have hh := checkedBlock33697 ⟨k-33697, by omega⟩
    change (Nat.sqrt (94 * (6 * (33697 + (k-33697)))^2 + 1))^2 ≠ (94 * (6 * (33697 + (k-33697)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 33888
  · skip
    have he : 33793 + (k - 33793) = k := by omega
    have hh := checkedBlock33793 ⟨k-33793, by omega⟩
    change (Nat.sqrt (94 * (6 * (33793 + (k-33793)))^2 + 1))^2 ≠ (94 * (6 * (33793 + (k-33793)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 33984
  · skip
    have he : 33889 + (k - 33889) = k := by omega
    have hh := checkedBlock33889 ⟨k-33889, by omega⟩
    change (Nat.sqrt (94 * (6 * (33889 + (k-33889)))^2 + 1))^2 ≠ (94 * (6 * (33889 + (k-33889)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 34080
  · skip
    have he : 33985 + (k - 33985) = k := by omega
    have hh := checkedBlock33985 ⟨k-33985, by omega⟩
    change (Nat.sqrt (94 * (6 * (33985 + (k-33985)))^2 + 1))^2 ≠ (94 * (6 * (33985 + (k-33985)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 34176
  · skip
    have he : 34081 + (k - 34081) = k := by omega
    have hh := checkedBlock34081 ⟨k-34081, by omega⟩
    change (Nat.sqrt (94 * (6 * (34081 + (k-34081)))^2 + 1))^2 ≠ (94 * (6 * (34081 + (k-34081)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 34272
  · skip
    have he : 34177 + (k - 34177) = k := by omega
    have hh := checkedBlock34177 ⟨k-34177, by omega⟩
    change (Nat.sqrt (94 * (6 * (34177 + (k-34177)))^2 + 1))^2 ≠ (94 * (6 * (34177 + (k-34177)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 34368
  · skip
    have he : 34273 + (k - 34273) = k := by omega
    have hh := checkedBlock34273 ⟨k-34273, by omega⟩
    change (Nat.sqrt (94 * (6 * (34273 + (k-34273)))^2 + 1))^2 ≠ (94 * (6 * (34273 + (k-34273)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 34464
  · skip
    have he : 34369 + (k - 34369) = k := by omega
    have hh := checkedBlock34369 ⟨k-34369, by omega⟩
    change (Nat.sqrt (94 * (6 * (34369 + (k-34369)))^2 + 1))^2 ≠ (94 * (6 * (34369 + (k-34369)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 34465 + (k - 34465) = k := by omega
  have hh := checkedBlock34465 ⟨k-34465, by omega⟩
  change (Nat.sqrt (94 * (6 * (34465 + (k-34465)))^2 + 1))^2 ≠ (94 * (6 * (34465 + (k-34465)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk34561 (k : ℕ) (hl : 34561 ≤ k) (hu : k ≤ 35520) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 34656
  · skip
    have he : 34561 + (k - 34561) = k := by omega
    have hh := checkedBlock34561 ⟨k-34561, by omega⟩
    change (Nat.sqrt (94 * (6 * (34561 + (k-34561)))^2 + 1))^2 ≠ (94 * (6 * (34561 + (k-34561)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 34752
  · skip
    have he : 34657 + (k - 34657) = k := by omega
    have hh := checkedBlock34657 ⟨k-34657, by omega⟩
    change (Nat.sqrt (94 * (6 * (34657 + (k-34657)))^2 + 1))^2 ≠ (94 * (6 * (34657 + (k-34657)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 34848
  · skip
    have he : 34753 + (k - 34753) = k := by omega
    have hh := checkedBlock34753 ⟨k-34753, by omega⟩
    change (Nat.sqrt (94 * (6 * (34753 + (k-34753)))^2 + 1))^2 ≠ (94 * (6 * (34753 + (k-34753)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 34944
  · skip
    have he : 34849 + (k - 34849) = k := by omega
    have hh := checkedBlock34849 ⟨k-34849, by omega⟩
    change (Nat.sqrt (94 * (6 * (34849 + (k-34849)))^2 + 1))^2 ≠ (94 * (6 * (34849 + (k-34849)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 35040
  · skip
    have he : 34945 + (k - 34945) = k := by omega
    have hh := checkedBlock34945 ⟨k-34945, by omega⟩
    change (Nat.sqrt (94 * (6 * (34945 + (k-34945)))^2 + 1))^2 ≠ (94 * (6 * (34945 + (k-34945)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 35136
  · skip
    have he : 35041 + (k - 35041) = k := by omega
    have hh := checkedBlock35041 ⟨k-35041, by omega⟩
    change (Nat.sqrt (94 * (6 * (35041 + (k-35041)))^2 + 1))^2 ≠ (94 * (6 * (35041 + (k-35041)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 35232
  · skip
    have he : 35137 + (k - 35137) = k := by omega
    have hh := checkedBlock35137 ⟨k-35137, by omega⟩
    change (Nat.sqrt (94 * (6 * (35137 + (k-35137)))^2 + 1))^2 ≠ (94 * (6 * (35137 + (k-35137)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 35328
  · skip
    have he : 35233 + (k - 35233) = k := by omega
    have hh := checkedBlock35233 ⟨k-35233, by omega⟩
    change (Nat.sqrt (94 * (6 * (35233 + (k-35233)))^2 + 1))^2 ≠ (94 * (6 * (35233 + (k-35233)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 35424
  · skip
    have he : 35329 + (k - 35329) = k := by omega
    have hh := checkedBlock35329 ⟨k-35329, by omega⟩
    change (Nat.sqrt (94 * (6 * (35329 + (k-35329)))^2 + 1))^2 ≠ (94 * (6 * (35329 + (k-35329)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 35425 + (k - 35425) = k := by omega
  have hh := checkedBlock35425 ⟨k-35425, by omega⟩
  change (Nat.sqrt (94 * (6 * (35425 + (k-35425)))^2 + 1))^2 ≠ (94 * (6 * (35425 + (k-35425)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk35521 (k : ℕ) (hl : 35521 ≤ k) (hu : k ≤ 36480) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 35616
  · skip
    have he : 35521 + (k - 35521) = k := by omega
    have hh := checkedBlock35521 ⟨k-35521, by omega⟩
    change (Nat.sqrt (94 * (6 * (35521 + (k-35521)))^2 + 1))^2 ≠ (94 * (6 * (35521 + (k-35521)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 35712
  · skip
    have he : 35617 + (k - 35617) = k := by omega
    have hh := checkedBlock35617 ⟨k-35617, by omega⟩
    change (Nat.sqrt (94 * (6 * (35617 + (k-35617)))^2 + 1))^2 ≠ (94 * (6 * (35617 + (k-35617)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 35808
  · skip
    have he : 35713 + (k - 35713) = k := by omega
    have hh := checkedBlock35713 ⟨k-35713, by omega⟩
    change (Nat.sqrt (94 * (6 * (35713 + (k-35713)))^2 + 1))^2 ≠ (94 * (6 * (35713 + (k-35713)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 35904
  · skip
    have he : 35809 + (k - 35809) = k := by omega
    have hh := checkedBlock35809 ⟨k-35809, by omega⟩
    change (Nat.sqrt (94 * (6 * (35809 + (k-35809)))^2 + 1))^2 ≠ (94 * (6 * (35809 + (k-35809)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 36000
  · skip
    have he : 35905 + (k - 35905) = k := by omega
    have hh := checkedBlock35905 ⟨k-35905, by omega⟩
    change (Nat.sqrt (94 * (6 * (35905 + (k-35905)))^2 + 1))^2 ≠ (94 * (6 * (35905 + (k-35905)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 36096
  · skip
    have he : 36001 + (k - 36001) = k := by omega
    have hh := checkedBlock36001 ⟨k-36001, by omega⟩
    change (Nat.sqrt (94 * (6 * (36001 + (k-36001)))^2 + 1))^2 ≠ (94 * (6 * (36001 + (k-36001)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 36192
  · skip
    have he : 36097 + (k - 36097) = k := by omega
    have hh := checkedBlock36097 ⟨k-36097, by omega⟩
    change (Nat.sqrt (94 * (6 * (36097 + (k-36097)))^2 + 1))^2 ≠ (94 * (6 * (36097 + (k-36097)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 36288
  · skip
    have he : 36193 + (k - 36193) = k := by omega
    have hh := checkedBlock36193 ⟨k-36193, by omega⟩
    change (Nat.sqrt (94 * (6 * (36193 + (k-36193)))^2 + 1))^2 ≠ (94 * (6 * (36193 + (k-36193)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 36384
  · skip
    have he : 36289 + (k - 36289) = k := by omega
    have hh := checkedBlock36289 ⟨k-36289, by omega⟩
    change (Nat.sqrt (94 * (6 * (36289 + (k-36289)))^2 + 1))^2 ≠ (94 * (6 * (36289 + (k-36289)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 36385 + (k - 36385) = k := by omega
  have hh := checkedBlock36385 ⟨k-36385, by omega⟩
  change (Nat.sqrt (94 * (6 * (36385 + (k-36385)))^2 + 1))^2 ≠ (94 * (6 * (36385 + (k-36385)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkChunk36481 (k : ℕ) (hl : 36481 ≤ k) (hu : k ≤ 36843) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases hk : k ≤ 36576
  · skip
    have he : 36481 + (k - 36481) = k := by omega
    have hh := checkedBlock36481 ⟨k-36481, by omega⟩
    change (Nat.sqrt (94 * (6 * (36481 + (k-36481)))^2 + 1))^2 ≠ (94 * (6 * (36481 + (k-36481)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 36672
  · skip
    have he : 36577 + (k - 36577) = k := by omega
    have hh := checkedBlock36577 ⟨k-36577, by omega⟩
    change (Nat.sqrt (94 * (6 * (36577 + (k-36577)))^2 + 1))^2 ≠ (94 * (6 * (36577 + (k-36577)))^2 + 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 36768
  · skip
    have he : 36673 + (k - 36673) = k := by omega
    have hh := checkedBlock36673 ⟨k-36673, by omega⟩
    change (Nat.sqrt (94 * (6 * (36673 + (k-36673)))^2 + 1))^2 ≠ (94 * (6 * (36673 + (k-36673)))^2 + 1) at hh
    simpa only [he] using hh
  have he : 36769 + (k - 36769) = k := by omega
  have hh := checkedBlock36769 ⟨k-36769, by omega⟩
  change (Nat.sqrt (94 * (6 * (36769 + (k-36769)))^2 + 1))^2 ≠ (94 * (6 * (36769 + (k-36769)))^2 + 1) at hh
  simpa only [he] using hh

private theorem checkedAll (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 36843) :
    (Nat.sqrt (94 * (6 * (k))^2 + 1))^2 ≠ (94 * (6 * (k))^2 + 1) := by
  by_cases h : k ≤ 960
  · exact checkChunk1 k (by omega) h
  by_cases h : k ≤ 1920
  · exact checkChunk961 k (by omega) h
  by_cases h : k ≤ 2880
  · exact checkChunk1921 k (by omega) h
  by_cases h : k ≤ 3840
  · exact checkChunk2881 k (by omega) h
  by_cases h : k ≤ 4800
  · exact checkChunk3841 k (by omega) h
  by_cases h : k ≤ 5760
  · exact checkChunk4801 k (by omega) h
  by_cases h : k ≤ 6720
  · exact checkChunk5761 k (by omega) h
  by_cases h : k ≤ 7680
  · exact checkChunk6721 k (by omega) h
  by_cases h : k ≤ 8640
  · exact checkChunk7681 k (by omega) h
  by_cases h : k ≤ 9600
  · exact checkChunk8641 k (by omega) h
  by_cases h : k ≤ 10560
  · exact checkChunk9601 k (by omega) h
  by_cases h : k ≤ 11520
  · exact checkChunk10561 k (by omega) h
  by_cases h : k ≤ 12480
  · exact checkChunk11521 k (by omega) h
  by_cases h : k ≤ 13440
  · exact checkChunk12481 k (by omega) h
  by_cases h : k ≤ 14400
  · exact checkChunk13441 k (by omega) h
  by_cases h : k ≤ 15360
  · exact checkChunk14401 k (by omega) h
  by_cases h : k ≤ 16320
  · exact checkChunk15361 k (by omega) h
  by_cases h : k ≤ 17280
  · exact checkChunk16321 k (by omega) h
  by_cases h : k ≤ 18240
  · exact checkChunk17281 k (by omega) h
  by_cases h : k ≤ 19200
  · exact checkChunk18241 k (by omega) h
  by_cases h : k ≤ 20160
  · exact checkChunk19201 k (by omega) h
  by_cases h : k ≤ 21120
  · exact checkChunk20161 k (by omega) h
  by_cases h : k ≤ 22080
  · exact checkChunk21121 k (by omega) h
  by_cases h : k ≤ 23040
  · exact checkChunk22081 k (by omega) h
  by_cases h : k ≤ 24000
  · exact checkChunk23041 k (by omega) h
  by_cases h : k ≤ 24960
  · exact checkChunk24001 k (by omega) h
  by_cases h : k ≤ 25920
  · exact checkChunk24961 k (by omega) h
  by_cases h : k ≤ 26880
  · exact checkChunk25921 k (by omega) h
  by_cases h : k ≤ 27840
  · exact checkChunk26881 k (by omega) h
  by_cases h : k ≤ 28800
  · exact checkChunk27841 k (by omega) h
  by_cases h : k ≤ 29760
  · exact checkChunk28801 k (by omega) h
  by_cases h : k ≤ 30720
  · exact checkChunk29761 k (by omega) h
  by_cases h : k ≤ 31680
  · exact checkChunk30721 k (by omega) h
  by_cases h : k ≤ 32640
  · exact checkChunk31681 k (by omega) h
  by_cases h : k ≤ 33600
  · exact checkChunk32641 k (by omega) h
  by_cases h : k ≤ 34560
  · exact checkChunk33601 k (by omega) h
  by_cases h : k ≤ 35520
  · exact checkChunk34561 k (by omega) h
  by_cases h : k ≤ 36480
  · exact checkChunk35521 k (by omega) h
  exact checkChunk36481 k (by omega) hu

private theorem logFloor : (7288927/500000 : ℝ) ≤ Real.log 2143295 := by
  have h := Real.sum_range_le_log_div (x := (46143/4240447 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8, (46143/4240447 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (140375075794136376608632020840706218800521506084067047569856097328105434928657103042853716639645358656/12899672185289462775253583791289348110445344926449163959858551849989449583807976099470704664711881361715 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8, (46143/4240447 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at h
  rw [hp, show (1+(46143/4240447:ℝ))/(1-(46143/4240447:ℝ)) = (2143295/2097152:ℝ) by norm_num] at h
  have he : Real.log 2143295 = 21 * Real.log 2 + Real.log (2143295/2097152) := by
    rw [show (2143295 : ℝ) = 2^21*(2143295/2097152) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [h, Real.log_two_gt_d9]

theorem target_bound : target_pred (7288927/500000 : ℝ) := by
  intro x y h
  obtain ⟨hx,hy,he⟩ := h
  have hymin : 221064 ≤ y := by
    by_contra! hn
    obtain ⟨k,hk⟩ := six_dvd x y he
    have hb := checkedAll k (by omega) (by omega)
    rw [← hk, ← he, Nat.sqrt_eq'] at hb
    exact hb rfl
  have hxy := Nat.pow_le_pow_left hymin 2
  have hxmin : 2143295 ≤ x := by
    by_contra! hn
    have hxl : x ≤ 2143294 := by omega
    have hsq := Nat.pow_le_pow_left hxl 2
    norm_num at hsq hxy
    omega
  exact logFloor.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hxmin))
end SharpBounds

#print axioms SharpBounds.target_bound
