import TwinBrunSieve.CompanionPrimeCounting
import TwinBrunSieve.H6RationalPowers

namespace TwinBrunSieve
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem h6PrimeBlock_rational_count_bound {N M : ℕ} {C r U : ℚ}
    (hN : 4 ≤ N) (hC : ((primeBlock N M).card : ℝ) ≤ (C : ℝ))
    (hr : 0 < r) (hroot : r^5 ≤ N) (hU : C*rationalH6RawUpper N r ≤ U) :
    (∑ p ∈ primeBlock N M, h6LocalExcess p) ≤ (U : ℝ) := by
  have hC0 : (0 : ℝ) ≤ C := (Nat.cast_nonneg _).trans hC
  calc
    _ ≤ (C : ℝ)*h6RawLocalMajorant N := h6PrimeBlock_excess_of_count hN hC
    _ ≤ (C : ℝ)*(rationalH6RawUpper N r : ℝ) := mul_le_mul_of_nonneg_left
      (h6RawLocalMajorant_rational_upper (by omega) hr hroot) hC0
    _ ≤ _ := by exact_mod_cast hU

def rationalBtCount (N M : ℕ) (L : ℚ) : ℚ :=
  2*((M : ℚ)-N)/(L+969/400)

theorem primeBlock_card_rational_bt {N M : ℕ} {L : ℚ} (hgap : 50+N < M)
    (hL : 0 < L+969/400) (hlog : (L : ℝ) ≤ Real.log ((M : ℝ)-N)) :
    ((primeBlock N M).card : ℝ) ≤ (rationalBtCount N M L : ℝ) := by
  have hlR : (0 : ℝ) < ((L+969/400 : ℚ) : ℝ) := by exact_mod_cast hL
  push_cast at hlR
  have hNM : (N : ℝ) ≤ M := by exact_mod_cast (show N ≤ M by omega)
  apply (primeBlock_card_bt24225 hgap).le.trans
  unfold rationalBtCount
  push_cast
  exact div_le_div_of_nonneg_left (by linarith) hlR (by linarith)

theorem h6PrimeBlock_rational_bt_bound {N M : ℕ} {L r U : ℚ}
    (hN : 4 ≤ N) (hgap : 50+N < M) (hL : 0 < L+969/400)
    (hlog : (L : ℝ) ≤ Real.log ((M : ℝ)-N))
    (hr : 0 < r) (hroot : r^5 ≤ N) (hU : rationalBtCount N M L*rationalH6RawUpper N r ≤ U) :
    (∑ p ∈ primeBlock N M, h6LocalExcess p) ≤ (U : ℝ) :=
  h6PrimeBlock_rational_count_bound hN (primeBlock_card_rational_bt hgap hL hlog) hr hroot hU

end TwinBrunSieve
