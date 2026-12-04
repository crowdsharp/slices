import TwinBrunSieve.TwinPrimeIntervals

namespace TwinBrunSieve.Certificate83

theorem count_mono {a b : ℝ} (h : a ≤ b) : twinPrimeCount a ≤ twinPrimeCount b := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hp₁,hp₂,hp₃,hp₄⟩ := mem_twinPrimeInterval.mp hp
  exact mem_twinPrimeInterval.mpr ⟨hp₁,hp₂,hp₃,by linarith⟩

end TwinBrunSieve.Certificate83
