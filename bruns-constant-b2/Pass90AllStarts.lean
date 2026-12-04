import Pass88Denom

namespace TwinBrunSieve.Certificate90
open Certificate53 Certificate69 Certificate70 Certificate73 Certificate74 Certificate76 Certificate88

private theorem twin_count_le_length {Q : ℝ} (hQ : 0≤Q) : (twinPrimeCount Q : ℝ) ≤ Q+1 := by
  have h : twinPrimeInterval 0 Q ⊆ Finset.range (⌊Q⌋₊+1) := by
    intro p hp
    have hu := (mem_twinPrimeInterval.mp hp).2.2.2
    rw [zero_add] at hu
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hu))
  have hc := Finset.card_le_card h
  rw [Finset.card_range] at hc
  have hc' : (twinPrimeCount Q : ℝ) ≤ (⌊Q⌋₊:ℝ)+1 := by exact_mod_cast hc
  linarith only [hc',Nat.floor_le hQ]

end TwinBrunSieve.Certificate90
