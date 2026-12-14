import GilbreathDifferencesDag.Specs

open scoped Classical

namespace GilbreathDifferencesDag.OdlyzkoZeroTwoPropagationAdapter


theorem odlyzko_zero_two_gilbreath_ok : GilbreathDifferencesDag.Specs.OdlyzkoZeroTwoPropagationAdapterSpec := by

  intro parity m L hm hL hlead htail
  have evenTail := (parity m hm).2
  constructor
  · rw [Specs.gilbreathRow, hlead]
    have h := htail 1 (by omega) hL
    have hpar := evenTail 1 (by omega)
    have hcases : Specs.gilbreathRow m 1 = 0 ∨ Specs.gilbreathRow m 1 = 2 := by omega
    change Int.natAbs ((Specs.gilbreathRow m 1 : ℤ) - 1) = 1
    rcases hcases with h0 | h2
    · rw [h0]
      decide
    · rw [h2]
      decide
  · intro k hk hkL
    rw [Specs.gilbreathRow]
    have ha := htail k hk (by omega)
    have hb := htail (k+1) (by omega) (by omega)
    omega


end GilbreathDifferencesDag.OdlyzkoZeroTwoPropagationAdapter
