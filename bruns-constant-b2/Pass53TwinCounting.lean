import Pass53FixedCutoffSieve
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import TwinBrunSieve.TwinPrimeIntervals

namespace TwinBrunSieve.Certificate53
open Set

theorem twinPrimeCount_mono {x y : ℝ} (hxy : x ≤ y) :
    twinPrimeCount x ≤ twinPrimeCount y := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hp,hp2,h0,hx⟩ := mem_twinPrimeInterval.mp hp
  exact mem_twinPrimeInterval.mpr ⟨hp,hp2,h0,by linarith⟩

/-- The isolated pair (3,5) plus every small exceptional twin in any interval
is bounded by the actual count up to Q. -/
theorem smallTwin_correction_le_count {x y Q : ℝ} (hQ : 3 ≤ Q) :
    1+(smallTwinPrimeInterval x y Q).card ≤ twinPrimeCount Q := by
  classical
  have hthree : 3 ∈ twinPrimeInterval 0 Q := by
    apply mem_twinPrimeInterval.mpr
    norm_num
    exact hQ
  have hs : smallTwinPrimeInterval x y Q ⊆ (twinPrimeInterval 0 Q).erase 3 := by
    intro p hp
    obtain ⟨hpi,h5,hpQ⟩ := mem_smallTwinPrimeInterval.mp hp
    obtain ⟨h1,h2,_,_⟩ := mem_twinPrimeInterval.mp hpi
    apply Finset.mem_erase.mpr
    exact ⟨by omega,mem_twinPrimeInterval.mpr
      ⟨h1,h2,by exact_mod_cast (by omega : 0 < p),by simpa using hpQ⟩⟩
  have hc := Finset.card_le_card hs
  have he := Finset.card_erase_add_one hthree
  unfold twinPrimeCount
  omega

end TwinBrunSieve.Certificate53
