import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Largest Known Prime Fermat Number F_n = 2^{2^n} + 1 Certified via Pépin's Test (F_n ≥ C) (`max{F_n = 2^(2^n) + 1 (n <= 4) : 3^((F_n - 1)/2) == F_n - 1 (mod F_n)} >= C  (257 -> sharp 65537)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ n ≤ 4 ∧ (3 ^ (2 ^ (2 ^ n - 1)) + 1) % (2 ^ (2 ^ n) + 1) = 0 ∧ C ≤ ((2 ^ (2 ^ n) + 1 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
private theorem modPow0 : (3:ℕ)^(2^0) % 65537 = 3 := by norm_num

private theorem modPow1 : (3:ℕ)^(2^1) % 65537 = 9 := by
  rw [show 2^1 = 2^0*2 by norm_num, pow_mul, Nat.pow_mod, modPow0]

private theorem modPow2 : (3:ℕ)^(2^2) % 65537 = 81 := by
  rw [show 2^2 = 2^1*2 by norm_num, pow_mul, Nat.pow_mod, modPow1]

private theorem modPow3 : (3:ℕ)^(2^3) % 65537 = 6561 := by
  rw [show 2^3 = 2^2*2 by norm_num, pow_mul, Nat.pow_mod, modPow2]

private theorem modPow4 : (3:ℕ)^(2^4) % 65537 = 54449 := by
  rw [show 2^4 = 2^3*2 by norm_num, pow_mul, Nat.pow_mod, modPow3]

private theorem modPow5 : (3:ℕ)^(2^5) % 65537 = 61869 := by
  rw [show 2^5 = 2^4*2 by norm_num, pow_mul, Nat.pow_mod, modPow4]

private theorem modPow6 : (3:ℕ)^(2^6) % 65537 = 19139 := by
  rw [show 2^6 = 2^5*2 by norm_num, pow_mul, Nat.pow_mod, modPow5]

private theorem modPow7 : (3:ℕ)^(2^7) % 65537 = 15028 := by
  rw [show 2^7 = 2^6*2 by norm_num, pow_mul, Nat.pow_mod, modPow6]

private theorem modPow8 : (3:ℕ)^(2^8) % 65537 = 282 := by
  rw [show 2^8 = 2^7*2 by norm_num, pow_mul, Nat.pow_mod, modPow7]

private theorem modPow9 : (3:ℕ)^(2^9) % 65537 = 13987 := by
  rw [show 2^9 = 2^8*2 by norm_num, pow_mul, Nat.pow_mod, modPow8]

private theorem modPow10 : (3:ℕ)^(2^10) % 65537 = 8224 := by
  rw [show 2^10 = 2^9*2 by norm_num, pow_mul, Nat.pow_mod, modPow9]

private theorem modPow11 : (3:ℕ)^(2^11) % 65537 = 65529 := by
  rw [show 2^11 = 2^10*2 by norm_num, pow_mul, Nat.pow_mod, modPow10]

private theorem modPow12 : (3:ℕ)^(2^12) % 65537 = 64 := by
  rw [show 2^12 = 2^11*2 by norm_num, pow_mul, Nat.pow_mod, modPow11]

private theorem modPow13 : (3:ℕ)^(2^13) % 65537 = 4096 := by
  rw [show 2^13 = 2^12*2 by norm_num, pow_mul, Nat.pow_mod, modPow12]

private theorem modPow14 : (3:ℕ)^(2^14) % 65537 = 65281 := by
  rw [show 2^14 = 2^13*2 by norm_num, pow_mul, Nat.pow_mod, modPow13]

private theorem modPow15 : (3:ℕ)^(2^15) % 65537 = 65536 := by
  rw [show 2^15 = 2^14*2 by norm_num, pow_mul, Nat.pow_mod, modPow14]

theorem target_bound : target_pred (65537) := by
  refine ⟨4,by norm_num,by norm_num,?_,by norm_num⟩
  rw [show (2:ℕ)^(2^4-1) = 2^15 by norm_num,
    show (2:ℕ)^(2^4)+1 = 65537 by norm_num, Nat.add_mod, modPow15]

end SharpBounds

#print axioms SharpBounds.target_bound
