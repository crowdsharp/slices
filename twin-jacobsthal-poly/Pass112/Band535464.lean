import Pass112.Band519080
import Pass112.Transport
import Pass112.Data535464
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger551848 : FineValid 551848 ⟨42462927442200840,42462927968762969,13221027877785185607,13221027963506539421,561441442751452469519248949919401640,true⟩ := by
  have h := ledger535464
  have h := raw_advance Raw112.raw535464 (by decide) (by decide) h
  have h := raw_advance Raw112.raw535976 (by decide) (by decide) h
  have h := raw_advance Raw112.raw536488 (by decide) (by decide) h
  have h := raw_advance Raw112.raw537000 (by decide) (by decide) h
  have h := raw_advance Raw112.raw537512 (by decide) (by decide) h
  have h := raw_advance Raw112.raw538024 (by decide) (by decide) h
  have h := raw_advance Raw112.raw538536 (by decide) (by decide) h
  have h := raw_advance Raw112.raw539048 (by decide) (by decide) h
  have h := raw_advance Raw112.raw539560 (by decide) (by decide) h
  have h := raw_advance Raw112.raw540072 (by decide) (by decide) h
  have h := raw_advance Raw112.raw540584 (by decide) (by decide) h
  have h := raw_advance Raw112.raw541096 (by decide) (by decide) h
  have h := raw_advance Raw112.raw541608 (by decide) (by decide) h
  have h := raw_advance Raw112.raw542120 (by decide) (by decide) h
  have h := raw_advance Raw112.raw542632 (by decide) (by decide) h
  have h := raw_advance Raw112.raw543144 (by decide) (by decide) h
  have h := raw_advance Raw112.raw543656 (by decide) (by decide) h
  have h := raw_advance Raw112.raw544168 (by decide) (by decide) h
  have h := raw_advance Raw112.raw544680 (by decide) (by decide) h
  have h := raw_advance Raw112.raw545192 (by decide) (by decide) h
  have h := raw_advance Raw112.raw545704 (by decide) (by decide) h
  have h := raw_advance Raw112.raw546216 (by decide) (by decide) h
  have h := raw_advance Raw112.raw546728 (by decide) (by decide) h
  have h := raw_advance Raw112.raw547240 (by decide) (by decide) h
  have h := raw_advance Raw112.raw547752 (by decide) (by decide) h
  have h := raw_advance Raw112.raw548264 (by decide) (by decide) h
  have h := raw_advance Raw112.raw548776 (by decide) (by decide) h
  have h := raw_advance Raw112.raw549288 (by decide) (by decide) h
  have h := raw_advance Raw112.raw549800 (by decide) (by decide) h
  have h := raw_advance Raw112.raw550312 (by decide) (by decide) h
  have h := raw_advance Raw112.raw550824 (by decide) (by decide) h
  have h := raw_advance Raw112.raw551336 (by decide) (by decide) h
  exact h
theorem partial551848 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 551848) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger551848 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
