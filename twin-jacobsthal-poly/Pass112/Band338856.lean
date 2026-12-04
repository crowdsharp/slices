import Pass112.Band322472
import Pass112.Transport
import Pass112.Data338856
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger355240 : FineValid 355240 ⟨43921940754156261,43921941298795461,12780548849141910942,12780548934853787104,561440948034545674305153985519990624,true⟩ := by
  have h := ledger338856
  have h := raw_advance Raw112.raw338856 (by decide) (by decide) h
  have h := raw_advance Raw112.raw339368 (by decide) (by decide) h
  have h := raw_advance Raw112.raw339880 (by decide) (by decide) h
  have h := raw_advance Raw112.raw340392 (by decide) (by decide) h
  have h := raw_advance Raw112.raw340904 (by decide) (by decide) h
  have h := raw_advance Raw112.raw341416 (by decide) (by decide) h
  have h := raw_advance Raw112.raw341928 (by decide) (by decide) h
  have h := raw_advance Raw112.raw342440 (by decide) (by decide) h
  have h := raw_advance Raw112.raw342952 (by decide) (by decide) h
  have h := raw_advance Raw112.raw343464 (by decide) (by decide) h
  have h := raw_advance Raw112.raw343976 (by decide) (by decide) h
  have h := raw_advance Raw112.raw344488 (by decide) (by decide) h
  have h := raw_advance Raw112.raw345000 (by decide) (by decide) h
  have h := raw_advance Raw112.raw345512 (by decide) (by decide) h
  have h := raw_advance Raw112.raw346024 (by decide) (by decide) h
  have h := raw_advance Raw112.raw346536 (by decide) (by decide) h
  have h := raw_advance Raw112.raw347048 (by decide) (by decide) h
  have h := raw_advance Raw112.raw347560 (by decide) (by decide) h
  have h := raw_advance Raw112.raw348072 (by decide) (by decide) h
  have h := raw_advance Raw112.raw348584 (by decide) (by decide) h
  have h := raw_advance Raw112.raw349096 (by decide) (by decide) h
  have h := raw_advance Raw112.raw349608 (by decide) (by decide) h
  have h := raw_advance Raw112.raw350120 (by decide) (by decide) h
  have h := raw_advance Raw112.raw350632 (by decide) (by decide) h
  have h := raw_advance Raw112.raw351144 (by decide) (by decide) h
  have h := raw_advance Raw112.raw351656 (by decide) (by decide) h
  have h := raw_advance Raw112.raw352168 (by decide) (by decide) h
  have h := raw_advance Raw112.raw352680 (by decide) (by decide) h
  have h := raw_advance Raw112.raw353192 (by decide) (by decide) h
  have h := raw_advance Raw112.raw353704 (by decide) (by decide) h
  have h := raw_advance Raw112.raw354216 (by decide) (by decide) h
  have h := raw_advance Raw112.raw354728 (by decide) (by decide) h
  exact h
theorem partial355240 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 355240) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger355240 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
