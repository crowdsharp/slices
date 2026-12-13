import LehmerTotientDag.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LehmerTotientDag.SemiprimeLehmerEliminator

open Specs

theorem semiprime_lehmer_ok : SemiprimeLehmerEliminatorSpec := by
  intro p q hp hq hpq
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq.ne),
    Nat.totient_prime hp, Nat.totient_prime hq]
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  by_cases h : p = 2
  · subst p
    change (2 * q - 1) % (1 * (q - 1)) ≠ 0
    have hrep : 2 * q - 1 = 1 + (q - 1) * 2 := by omega
    rw [one_mul, hrep, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < q - 1)]
    decide
  let a := p - 1
  let b := q - 1
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hb : 3 ≤ b := by dsimp [b]; omega
  have hr : p * q - 1 = a * b + (a + b) := by
    have hp' : p = a + 1 := by dsimp [a]; omega
    have hq' : q = b + 1 := by dsimp [b]; omega
    rw [hp', hq']
    have hxy : (a + 1) * (b + 1) = a * b + (a + b) + 1 := by ring
    omega
  have hab : a + b < a * b := by
    have has : a - 2 + 2 = a := by omega
    have hbs : b - 3 + 3 = b := by omega
    have hx : a * b = (a - 2) * (b - 3) + 3 * (a - 2) + 2 * (b - 3) + 6 := by
      conv_lhs => rw [← has, ← hbs]
      ring
    omega
  change (p * q - 1) % (a * b) ≠ 0
  rw [hr, Nat.add_comm (a * b), Nat.add_mod_right, Nat.mod_eq_of_lt hab]
  omega

#print axioms semiprime_lehmer_ok

end LehmerTotientDag.SemiprimeLehmerEliminator
