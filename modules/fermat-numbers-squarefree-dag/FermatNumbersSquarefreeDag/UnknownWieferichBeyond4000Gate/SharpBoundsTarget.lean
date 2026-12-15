import FermatNumbersSquarefreeDag.Specs

open scoped Classical

namespace FermatNumbersSquarefreeDag.UnknownWieferichBeyond4000Gate


theorem unknown_wieferich_4000_gate_ok : FermatNumbersSquarefreeDag.Specs.UnknownWieferichBeyond4000GateSpec := by
  intro order wieferich small tail m p hp hsq
  by_cases h : p ≤ 4000
  · exact small m p hp h hsq
  have hpDiv : p ∣ (2^(2^m)+1) := (show p ∣ p^2 from ⟨p, by rw [Nat.pow_two]⟩).trans hsq
  exact tail m p hp (by omega) (order m p hp hpDiv).2 (wieferich order m p hp hsq) hsq

end FermatNumbersSquarefreeDag.UnknownWieferichBeyond4000Gate
