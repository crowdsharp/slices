import FourExponentialsDag.Specs
import Mathlib.RingTheory.Algebraic.Integral

namespace FourExponentialsDag.PositiveIntegerPowerTranscendentalAdapter

open Specs

theorem exp_nat_mul_transc_iff_ok : PositiveIntegerPowerTranscendentalAdapterSpec := by
  intro z m hm
  rw [Complex.exp_nat_mul]
  exact ⟨fun h ha => h (ha.pow m), fun h => h.pow (by omega)⟩

#print axioms exp_nat_mul_transc_iff_ok

end FourExponentialsDag.PositiveIntegerPowerTranscendentalAdapter
