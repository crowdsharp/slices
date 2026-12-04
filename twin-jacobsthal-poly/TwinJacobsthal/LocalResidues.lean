import TwinJacobsthal.Periodicity

namespace TwinJacobsthal

/-- The twin shift leaves precisely the residue 5 modulo 6. -/
theorem twin_mod_six (x : ℤ) : PairGood 6 x (x + 2) ↔ x % 6 = 5 := by
  have h1 : Int.gcd x 6 = Int.gcd (x % 6) 6 :=
    gcd_eq_of_mod_eq (Int.emod_emod x 6).symm
  have h2 : Int.gcd (x + 2) 6 = Int.gcd ((x % 6) + 2) 6 :=
    gcd_eq_of_mod_eq (by
      change (x + 2) % 6 = (x % 6 + 2) % 6
      omega)
  have hlo := Int.emod_nonneg x (by decide : (6 : ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 6)
  have hc : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨
      x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by omega
  unfold PairGood
  change (Int.gcd x 6 = 1 ∧ Int.gcd (x + 2) 6 = 1) ↔ _
  rw [h1, h2]
  rcases hc with h | h | h | h | h | h <;> rw [h] <;> decide

/-- For every shift divisible by 6, both positions have the same gcd with 6. -/
theorem sexy_mod_six (x : ℤ) (k : ℕ) :
    PairGood 6 x (x + 6 * k) ↔ x % 6 = 1 ∨ x % 6 = 5 := by
  have h1 : Int.gcd x 6 = Int.gcd (x % 6) 6 :=
    gcd_eq_of_mod_eq (Int.emod_emod x 6).symm
  have h2 : Int.gcd (x + 6 * k) 6 = Int.gcd x 6 :=
    gcd_eq_of_mod_eq (by
      change (x + 6 * (k : ℤ)) % 6 = x % 6
      omega)
  have hlo := Int.emod_nonneg x (by decide : (6 : ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 6)
  have hc : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨
      x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by omega
  unfold PairGood
  change (Int.gcd x 6 = 1 ∧ Int.gcd (x + 6 * k) 6 = 1) ↔ _
  rw [h2, h1]
  rcases hc with h | h | h | h | h | h <;> rw [h] <;> decide

end TwinJacobsthal
