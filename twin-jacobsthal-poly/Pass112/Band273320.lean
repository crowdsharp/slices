import Pass112.Band256936
import Pass112.Transport
import Pass112.Data273320
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger289704 : FineValid 289704 ⟨44638081346360427,44638081899874620,12576614943823231836,12576615029527060928,561423567226492522518691587880723930,true⟩ := by
  have h := ledger273320
  have h := raw_advance Raw112.raw273320 (by decide) (by decide) h
  have h := raw_advance Raw112.raw273832 (by decide) (by decide) h
  have h := raw_advance Raw112.raw274344 (by decide) (by decide) h
  have h := raw_advance Raw112.raw274856 (by decide) (by decide) h
  have h := raw_advance Raw112.raw275368 (by decide) (by decide) h
  have h := raw_advance Raw112.raw275880 (by decide) (by decide) h
  have h := raw_advance Raw112.raw276392 (by decide) (by decide) h
  have h := raw_advance Raw112.raw276904 (by decide) (by decide) h
  have h := raw_advance Raw112.raw277416 (by decide) (by decide) h
  have h := raw_advance Raw112.raw277928 (by decide) (by decide) h
  have h := raw_advance Raw112.raw278440 (by decide) (by decide) h
  have h := raw_advance Raw112.raw278952 (by decide) (by decide) h
  have h := raw_advance Raw112.raw279464 (by decide) (by decide) h
  have h := raw_advance Raw112.raw279976 (by decide) (by decide) h
  have h := raw_advance Raw112.raw280488 (by decide) (by decide) h
  have h := raw_advance Raw112.raw281000 (by decide) (by decide) h
  have h := raw_advance Raw112.raw281512 (by decide) (by decide) h
  have h := raw_advance Raw112.raw282024 (by decide) (by decide) h
  have h := raw_advance Raw112.raw282536 (by decide) (by decide) h
  have h := raw_advance Raw112.raw283048 (by decide) (by decide) h
  have h := raw_advance Raw112.raw283560 (by decide) (by decide) h
  have h := raw_advance Raw112.raw284072 (by decide) (by decide) h
  have h := raw_advance Raw112.raw284584 (by decide) (by decide) h
  have h := raw_advance Raw112.raw285096 (by decide) (by decide) h
  have h := raw_advance Raw112.raw285608 (by decide) (by decide) h
  have h := raw_advance Raw112.raw286120 (by decide) (by decide) h
  have h := raw_advance Raw112.raw286632 (by decide) (by decide) h
  have h := raw_advance Raw112.raw287144 (by decide) (by decide) h
  have h := raw_advance Raw112.raw287656 (by decide) (by decide) h
  have h := raw_advance Raw112.raw288168 (by decide) (by decide) h
  have h := raw_advance Raw112.raw288680 (by decide) (by decide) h
  have h := raw_advance Raw112.raw289192 (by decide) (by decide) h
  exact h
theorem partial289704 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 289704) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger289704 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
