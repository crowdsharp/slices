import Pass112.Band240552
import Pass112.Transport
import Pass112.Data256936
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger273320 : FineValid 273320 ⟨44842367457797037,44842368013843110,12518398501670598480,12518398587371468571,561423567226492522518691587880723930,true⟩ := by
  have h := ledger256936
  have h := raw_advance Raw112.raw256936 (by decide) (by decide) h
  have h := raw_advance Raw112.raw257448 (by decide) (by decide) h
  have h := raw_advance Raw112.raw257960 (by decide) (by decide) h
  have h := raw_advance Raw112.raw258472 (by decide) (by decide) h
  have h := raw_advance Raw112.raw258984 (by decide) (by decide) h
  have h := raw_advance Raw112.raw259496 (by decide) (by decide) h
  have h := raw_advance Raw112.raw260008 (by decide) (by decide) h
  have h := raw_advance Raw112.raw260520 (by decide) (by decide) h
  have h := raw_advance Raw112.raw261032 (by decide) (by decide) h
  have h := raw_advance Raw112.raw261544 (by decide) (by decide) h
  have h := raw_advance Raw112.raw262056 (by decide) (by decide) h
  have h := raw_advance Raw112.raw262568 (by decide) (by decide) h
  have h := raw_advance Raw112.raw263080 (by decide) (by decide) h
  have h := raw_advance Raw112.raw263592 (by decide) (by decide) h
  have h := raw_advance Raw112.raw264104 (by decide) (by decide) h
  have h := raw_advance Raw112.raw264616 (by decide) (by decide) h
  have h := raw_advance Raw112.raw265128 (by decide) (by decide) h
  have h := raw_advance Raw112.raw265640 (by decide) (by decide) h
  have h := raw_advance Raw112.raw266152 (by decide) (by decide) h
  have h := raw_advance Raw112.raw266664 (by decide) (by decide) h
  have h := raw_advance Raw112.raw267176 (by decide) (by decide) h
  have h := raw_advance Raw112.raw267688 (by decide) (by decide) h
  have h := raw_advance Raw112.raw268200 (by decide) (by decide) h
  have h := raw_advance Raw112.raw268712 (by decide) (by decide) h
  have h := raw_advance Raw112.raw269224 (by decide) (by decide) h
  have h := raw_advance Raw112.raw269736 (by decide) (by decide) h
  have h := raw_advance Raw112.raw270248 (by decide) (by decide) h
  have h := raw_advance Raw112.raw270760 (by decide) (by decide) h
  have h := raw_advance Raw112.raw271272 (by decide) (by decide) h
  have h := raw_advance Raw112.raw271784 (by decide) (by decide) h
  have h := raw_advance Raw112.raw272296 (by decide) (by decide) h
  have h := raw_advance Raw112.raw272808 (by decide) (by decide) h
  exact h
theorem partial273320 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 273320) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger273320 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
