import Pass112.Band715688
import Pass112.Transport
import Pass112.Data732072
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger748456 : FineValid 748456 ⟨41508579942224935,41508580456967113,13525767649640933902,13525767735365481545,561441442751452469519248949919401640,true⟩ := by
  have h := ledger732072
  have h := raw_advance Raw112.raw732072 (by decide) (by decide) h
  have h := raw_advance Raw112.raw732584 (by decide) (by decide) h
  have h := raw_advance Raw112.raw733096 (by decide) (by decide) h
  have h := raw_advance Raw112.raw733608 (by decide) (by decide) h
  have h := raw_advance Raw112.raw734120 (by decide) (by decide) h
  have h := raw_advance Raw112.raw734632 (by decide) (by decide) h
  have h := raw_advance Raw112.raw735144 (by decide) (by decide) h
  have h := raw_advance Raw112.raw735656 (by decide) (by decide) h
  have h := raw_advance Raw112.raw736168 (by decide) (by decide) h
  have h := raw_advance Raw112.raw736680 (by decide) (by decide) h
  have h := raw_advance Raw112.raw737192 (by decide) (by decide) h
  have h := raw_advance Raw112.raw737704 (by decide) (by decide) h
  have h := raw_advance Raw112.raw738216 (by decide) (by decide) h
  have h := raw_advance Raw112.raw738728 (by decide) (by decide) h
  have h := raw_advance Raw112.raw739240 (by decide) (by decide) h
  have h := raw_advance Raw112.raw739752 (by decide) (by decide) h
  have h := raw_advance Raw112.raw740264 (by decide) (by decide) h
  have h := raw_advance Raw112.raw740776 (by decide) (by decide) h
  have h := raw_advance Raw112.raw741288 (by decide) (by decide) h
  have h := raw_advance Raw112.raw741800 (by decide) (by decide) h
  have h := raw_advance Raw112.raw742312 (by decide) (by decide) h
  have h := raw_advance Raw112.raw742824 (by decide) (by decide) h
  have h := raw_advance Raw112.raw743336 (by decide) (by decide) h
  have h := raw_advance Raw112.raw743848 (by decide) (by decide) h
  have h := raw_advance Raw112.raw744360 (by decide) (by decide) h
  have h := raw_advance Raw112.raw744872 (by decide) (by decide) h
  have h := raw_advance Raw112.raw745384 (by decide) (by decide) h
  have h := raw_advance Raw112.raw745896 (by decide) (by decide) h
  have h := raw_advance Raw112.raw746408 (by decide) (by decide) h
  have h := raw_advance Raw112.raw746920 (by decide) (by decide) h
  have h := raw_advance Raw112.raw747432 (by decide) (by decide) h
  have h := raw_advance Raw112.raw747944 (by decide) (by decide) h
  exact h
theorem partial748456 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 748456) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger748456 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
