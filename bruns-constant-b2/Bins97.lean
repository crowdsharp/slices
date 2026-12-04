import Bins97_000
import Bins97_015
import Bins97_030
import Bins97_045
import Bins97_060
import Bins97_075
import Bins97_090
import Bins97_105
import Bins97_120
import Bins97_135
import Bins97_150
import Bins97_165
import Bins97_180
import Bins97_195
import Bins97_210
import Bins97_225
import Bins97_240

namespace TwinBrunSieve.Certificate97
open scoped BigOperators
theorem codes_total : (∑ i ∈ Finset.range 255, code97 (i+2)) = 683046570 := by
  have split (a n : ℕ) : (∑ i ∈ Finset.range (a+n), code97 (i+2)) =
      (∑ i ∈ Finset.range a, code97 (i+2)) + ∑ i ∈ Finset.range n, code97 (a+i+2) := by
    rw [Finset.sum_range_add]
  rw [show 255=240+15 from rfl,split 240 15,block240]
  rw [show 240=225+15 from rfl,split 225 15,block225]
  rw [show 225=210+15 from rfl,split 210 15,block210]
  rw [show 210=195+15 from rfl,split 195 15,block195]
  rw [show 195=180+15 from rfl,split 180 15,block180]
  rw [show 180=165+15 from rfl,split 165 15,block165]
  rw [show 165=150+15 from rfl,split 150 15,block150]
  rw [show 150=135+15 from rfl,split 135 15,block135]
  rw [show 135=120+15 from rfl,split 120 15,block120]
  rw [show 120=105+15 from rfl,split 105 15,block105]
  rw [show 105=90+15 from rfl,split 90 15,block90]
  rw [show 90=75+15 from rfl,split 75 15,block75]
  rw [show 75=60+15 from rfl,split 60 15,block60]
  rw [show 60=45+15 from rfl,split 45 15,block45]
  rw [show 45=30+15 from rfl,split 30 15,block30]
  rw [show 30=15+15 from rfl,split 15 15,block15]
  have h := block0
  norm_num only [Nat.zero_add] at h
  rw [h]
end TwinBrunSieve.Certificate97
