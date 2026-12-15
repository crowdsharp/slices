import FeitThompsonRepunitsDag.Specs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Tactic.Ring

open scoped Classical

namespace FeitThompsonRepunitsDag.EvenPrimeTwoCompleteEliminator


theorem even_prime_two_ft_ok : FeitThompsonRepunitsDag.Specs.EvenPrimeTwoCompleteEliminatorSpec := by
  intro p q hp hq hne hh
  have squareQuotient (a : ℕ) (ha : 2 ≤ a) : (a ^ 2 - 1) / (a - 1) = a + 1 := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
    have hz : (2+b)^2 - 1 = ((2+b)-1) * ((2+b)+1) := by
      have hv : 2+b-1 = b+1 := by omega
      rw [hv]
      have h : (2+b)^2 = (b+1)*((2+b)+1)+1 := by ring
      rw [h, Nat.add_sub_cancel]
    rw [hz, Nat.mul_comm, Nat.mul_div_cancel _ (by omega)]
  have oddRep (a : ℕ) (ha : 1 ≤ a) : (2 ^ a - 1) % 2 = 1 := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [Nat.add_comm 1 b, pow_succ]
    have hp := Nat.two_pow_pos b
    omega
  rcases hh with rfl | rfl
  · rw [squareQuotient q hq.two_le]
    change ¬ (q + 1) ∣ (2 ^ q - 1) / 1
    rw [Nat.div_one]
    have hqo := hq.eq_two_or_odd.resolve_left (Ne.symm hne)
    intro hd
    have hEven : 2 ∣ q + 1 := by omega
    have := hEven.trans hd
    have := oddRep q (by have := hq.two_le; omega)
    omega
  · rw [squareQuotient p hp.two_le]
    change ¬ (2 ^ p - 1) / 1 ∣ p + 1
    rw [Nat.div_one]
    have hp₃ : 3 ≤ p := by have := hp.two_le; omega
    have hlt : p + 1 < 2 ^ p - 1 := by
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hp₃
      rw [pow_add]
      have h : b < 2 ^ b := Nat.lt_two_pow_self
      omega
    exact fun hd => (Nat.not_le_of_gt hlt) (Nat.le_of_dvd (by omega) hd)

end FeitThompsonRepunitsDag.EvenPrimeTwoCompleteEliminator
