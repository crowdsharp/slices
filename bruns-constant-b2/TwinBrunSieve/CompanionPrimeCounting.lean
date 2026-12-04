import BrunTitchmarsh.GlobalStrongBounds
import TwinBrunSieve.H6BlockAssembly

namespace TwinBrunSieve
open scoped BigOperators
set_option maxHeartbeats 1000000

/-- Both projects use the interval open at N and closed at M. -/
theorem primeBlock_eq_companion_interval (N M : ℕ) :
    primeBlock N M = BrunTitchmarsh.primeInterval N ((M : ℝ)-N) := by
  ext p
  rw [mem_primeBlock,BrunTitchmarsh.mem_primeInterval]
  rw [show (N : ℝ)+((M : ℝ)-N)=(M : ℝ) by ring]
  constructor
  · rintro ⟨hn,hm,hp⟩
    exact ⟨hp,by exact_mod_cast hn,by exact_mod_cast hm⟩
  · rintro ⟨hp,hn,hm⟩
    exact ⟨by exact_mod_cast hn,by exact_mod_cast hm,hp⟩

/-- Unconditional import of the companion's global +2.4225 theorem. -/
theorem primeBlock_card_bt24225 {N M : ℕ} (hgap : 50+N < M) :
    ((primeBlock N M).card : ℝ) <
      2*((M : ℝ)-N)/(Real.log ((M : ℝ)-N)+969/400) := by
  rw [primeBlock_eq_companion_interval]
  apply BrunTitchmarsh.primeInterval_card_24225_all_lengths (Nat.cast_nonneg N)
  have h : (50 : ℝ)+N < M := by exact_mod_cast hgap
  linarith

end TwinBrunSieve
