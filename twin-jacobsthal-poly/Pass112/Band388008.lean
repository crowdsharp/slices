import Pass112.Band371624
import Pass112.Transport
import Pass112.Data388008
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger404392 : FineValid 404392 ⟨43485655758502692,43485656297735736,12910139936306444897,12910140022021988490,561440948034545674305153985519990624,true⟩ := by
  have h := ledger388008
  have h := raw_advance Raw112.raw388008 (by decide) (by decide) h
  have h := raw_advance Raw112.raw388520 (by decide) (by decide) h
  have h := raw_advance Raw112.raw389032 (by decide) (by decide) h
  have h := raw_advance Raw112.raw389544 (by decide) (by decide) h
  have h := raw_advance Raw112.raw390056 (by decide) (by decide) h
  have h := raw_advance Raw112.raw390568 (by decide) (by decide) h
  have h := raw_advance Raw112.raw391080 (by decide) (by decide) h
  have h := raw_advance Raw112.raw391592 (by decide) (by decide) h
  have h := raw_advance Raw112.raw392104 (by decide) (by decide) h
  have h := raw_advance Raw112.raw392616 (by decide) (by decide) h
  have h := raw_advance Raw112.raw393128 (by decide) (by decide) h
  have h := raw_advance Raw112.raw393640 (by decide) (by decide) h
  have h := raw_advance Raw112.raw394152 (by decide) (by decide) h
  have h := raw_advance Raw112.raw394664 (by decide) (by decide) h
  have h := raw_advance Raw112.raw395176 (by decide) (by decide) h
  have h := raw_advance Raw112.raw395688 (by decide) (by decide) h
  have h := raw_advance Raw112.raw396200 (by decide) (by decide) h
  have h := raw_advance Raw112.raw396712 (by decide) (by decide) h
  have h := raw_advance Raw112.raw397224 (by decide) (by decide) h
  have h := raw_advance Raw112.raw397736 (by decide) (by decide) h
  have h := raw_advance Raw112.raw398248 (by decide) (by decide) h
  have h := raw_advance Raw112.raw398760 (by decide) (by decide) h
  have h := raw_advance Raw112.raw399272 (by decide) (by decide) h
  have h := raw_advance Raw112.raw399784 (by decide) (by decide) h
  have h := raw_advance Raw112.raw400296 (by decide) (by decide) h
  have h := raw_advance Raw112.raw400808 (by decide) (by decide) h
  have h := raw_advance Raw112.raw401320 (by decide) (by decide) h
  have h := raw_advance Raw112.raw401832 (by decide) (by decide) h
  have h := raw_advance Raw112.raw402344 (by decide) (by decide) h
  have h := raw_advance Raw112.raw402856 (by decide) (by decide) h
  have h := raw_advance Raw112.raw403368 (by decide) (by decide) h
  have h := raw_advance Raw112.raw403880 (by decide) (by decide) h
  exact h
theorem partial404392 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 404392) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger404392 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
