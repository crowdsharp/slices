import BrocardPrimeSquaresDag.Specs
import Mathlib.Tactic.Ring

namespace BrocardPrimeSquaresDag.ConsecutiveOddPrimeSquareSpanAdapter

theorem odd_prime_sq_span_ok : Specs.ConsecutiveOddPrimeSquareSpanAdapterSpec := by
  intro p q h
  obtain ⟨hp,hq,hp₃,hpq,_⟩ := h
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hgap : p+2 ≤ q := by omega
  refine ⟨hgap, Nat.le_sub_of_add_le ?_⟩
  calc
    4*p+4 + p^2 = (p+2)^2 := by ring
    _ ≤ q^2 := Nat.pow_le_pow_left hgap _

#print axioms odd_prime_sq_span_ok
end BrocardPrimeSquaresDag.ConsecutiveOddPrimeSquareSpanAdapter
