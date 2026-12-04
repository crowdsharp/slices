import Count110
import Brun109
import Brun107
import Brun104
import Brun100
import Brun98
import Brun97
import BrunCombined94

namespace TwinBrunSieve.Certificate110Brun
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
open Certificate77 Certificate91 Certificate92 MeasureTheory Set Real Filter Topology

theorem bootstrap_pointwise {y : ℝ} (hy : 0<y) (hl : 4096≤Real.log y) :
    (twinPrimeCount y:ℝ) < 8*twinConstant*y/(Real.log y*(Real.log y+51/4)) := by
  have hz : twinPrimeCount 0=0 := by
    unfold twinPrimeCount
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_not_mem
    intro p hp
    have k := mem_twinPrimeInterval.mp hp
    linarith only [k.2.2.1,k.2.2.2]
  simpa only [zero_add,hz,Nat.sub_zero] using Certificate110.bootstrap_shift_every_origin (x:=0) (by norm_num) hy hl

end TwinBrunSieve.Certificate110Brun
