import Pass112.Band207784
import Pass112.Transport
import Pass112.Data224168
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger240552 : FineValid 240552 ⟨45307758965809601,45307759527623876,12390691514153256694,12390691599846303301,561423567226492522518691587880723930,true⟩ := by
  have h := ledger224168
  have h := raw_advance Raw112.raw224168 (by decide) (by decide) h
  have h := raw_advance Raw112.raw224680 (by decide) (by decide) h
  have h := raw_advance Raw112.raw225192 (by decide) (by decide) h
  have h := raw_advance Raw112.raw225704 (by decide) (by decide) h
  have h := raw_advance Raw112.raw226216 (by decide) (by decide) h
  have h := raw_advance Raw112.raw226728 (by decide) (by decide) h
  have h := raw_advance Raw112.raw227240 (by decide) (by decide) h
  have h := raw_advance Raw112.raw227752 (by decide) (by decide) h
  have h := raw_advance Raw112.raw228264 (by decide) (by decide) h
  have h := raw_advance Raw112.raw228776 (by decide) (by decide) h
  have h := raw_advance Raw112.raw229288 (by decide) (by decide) h
  have h := raw_advance Raw112.raw229800 (by decide) (by decide) h
  have h := raw_advance Raw112.raw230312 (by decide) (by decide) h
  have h := raw_advance Raw112.raw230824 (by decide) (by decide) h
  have h := raw_advance Raw112.raw231336 (by decide) (by decide) h
  have h := raw_advance Raw112.raw231848 (by decide) (by decide) h
  have h := raw_advance Raw112.raw232360 (by decide) (by decide) h
  have h := raw_advance Raw112.raw232872 (by decide) (by decide) h
  have h := raw_advance Raw112.raw233384 (by decide) (by decide) h
  have h := raw_advance Raw112.raw233896 (by decide) (by decide) h
  have h := raw_advance Raw112.raw234408 (by decide) (by decide) h
  have h := raw_advance Raw112.raw234920 (by decide) (by decide) h
  have h := raw_advance Raw112.raw235432 (by decide) (by decide) h
  have h := raw_advance Raw112.raw235944 (by decide) (by decide) h
  have h := raw_advance Raw112.raw236456 (by decide) (by decide) h
  have h := raw_advance Raw112.raw236968 (by decide) (by decide) h
  have h := raw_advance Raw112.raw237480 (by decide) (by decide) h
  have h := raw_advance Raw112.raw237992 (by decide) (by decide) h
  have h := raw_advance Raw112.raw238504 (by decide) (by decide) h
  have h := raw_advance Raw112.raw239016 (by decide) (by decide) h
  have h := raw_advance Raw112.raw239528 (by decide) (by decide) h
  have h := raw_advance Raw112.raw240040 (by decide) (by decide) h
  exact h
theorem partial240552 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 240552) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger240552 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
