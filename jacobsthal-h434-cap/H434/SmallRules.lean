import H434.Wheel
import JacobsthalFormal.TotientPeriod
import Mathlib.Tactic.NormNum.Prime

namespace JacobsthalH434

open JacobsthalLean JacobsthalFormal

def smallWheel : ℕ := 1155

private theorem small_totient : coprimeCount smallWheel 0 smallWheel = 480 := by
  rw [coprimeCount_period_totient, show smallWheel = 11 * (7 * (5 * 3)) by rfl,
    Nat.totient_mul (by decide : Nat.Coprime 11 (7 * (5 * 3))),
    Nat.totient_mul (by decide : Nat.Coprime 7 (5 * 3)),
    Nat.totient_mul (by decide : Nat.Coprime 5 3)]
  norm_num [Nat.totient_prime (by norm_num1 : Nat.Prime 11),
    Nat.totient_prime (by norm_num1 : Nat.Prime 7),
    Nat.totient_prime (by norm_num1 : Nat.Prime 5),
    Nat.totient_prime (by norm_num1 : Nat.Prime 3)]

theorem small_lower (n v : ℕ) (h : Lower smallWheel (n % smallWheel) v) :
    Lower smallWheel n (n / smallWheel * 480 + v) := by
  simpa only [small_totient] using lower_period_extension h

theorem small_upper (n v : ℕ) (h : Upper smallWheel (n % smallWheel) v) :
    Upper smallWheel n (n / smallWheel * 480 + v) := by
  simpa only [small_totient] using upper_period_extension h

theorem lower_via_small (n l u : ℕ) (hl : Lower smallWheel n l)
    (hu : Upper smallWheel ((n + 13 - 1) / 13) u) : Lower wheel n (l - u) := by
  rw [show wheel = 13 * smallWheel by rfl]
  exact lower_delete 13 smallWheel n l u (by norm_num1) (by decide) hl hu

theorem upper_via_small (n u l : ℕ) (hu : Upper smallWheel n u)
    (hl : Lower smallWheel (n / 13) l) : Upper wheel n (u - l) := by
  rw [show wheel = 13 * smallWheel by rfl]
  exact upper_delete 13 smallWheel n u l (by norm_num1) (by decide) hu hl

end JacobsthalH434
