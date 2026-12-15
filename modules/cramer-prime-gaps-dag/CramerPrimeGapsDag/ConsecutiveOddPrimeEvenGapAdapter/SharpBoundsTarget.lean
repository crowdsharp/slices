import CramerPrimeGapsDag.Specs

open scoped Classical

namespace CramerPrimeGapsDag.ConsecutiveOddPrimeEvenGapAdapter


theorem consecutive_odd_even_gap_ok : CramerPrimeGapsDag.Specs.ConsecutiveOddPrimeEvenGapAdapterSpec := by
  intro p q hp hpq hpp hqq
  obtain ⟨a, ha⟩ := hpp.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := hqq.odd_of_ne_two (by omega)
  constructor <;> omega

end CramerPrimeGapsDag.ConsecutiveOddPrimeEvenGapAdapter
