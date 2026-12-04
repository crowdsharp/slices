import Final92
import DensityRefinement93
import BrunFourier91

namespace TwinBrunSieve.Certificate94Brun
open Certificate77 Certificate91 Certificate92 MeasureTheory Set Real Filter Topology

private theorem saved_integrable {a b : ℝ} (ha : 1<a) (hab : a≤b) :
    IntervalIntegrable Certificate93Brun.savedDensity volume a b := by
  have h0 := zero_lt_one.trans ha
  have hc : ContinuousOn Certificate93Brun.savedDensity (Icc a b) :=
    (continuousOn_const.div ((Real.continuousOn_log.mono fun t ht => (h0.trans_le ht.1).ne').pow 3)
      (fun t ht => pow_ne_zero _ (Real.log_pos (ha.trans_le ht.1)).ne')).div continuousOn_id (fun t ht => (h0.trans_le ht.1).ne')
  exact hc.intervalIntegrable_of_Icc hab

end TwinBrunSieve.Certificate94Brun
