import Pass112.Band748456
import Pass112.Transport
import Pass112.Data764840
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger781224 : FineValid 781224 ⟨41376497568072738,41376498081179403,13568617152240880941,13568617237965754617,561441442751452469519248949919401640,true⟩ := by
  have h := ledger764840
  have h := raw_advance Raw112.raw764840 (by decide) (by decide) h
  have h := raw_advance Raw112.raw765352 (by decide) (by decide) h
  have h := raw_advance Raw112.raw765864 (by decide) (by decide) h
  have h := raw_advance Raw112.raw766376 (by decide) (by decide) h
  have h := raw_advance Raw112.raw766888 (by decide) (by decide) h
  have h := raw_advance Raw112.raw767400 (by decide) (by decide) h
  have h := raw_advance Raw112.raw767912 (by decide) (by decide) h
  have h := raw_advance Raw112.raw768424 (by decide) (by decide) h
  have h := raw_advance Raw112.raw768936 (by decide) (by decide) h
  have h := raw_advance Raw112.raw769448 (by decide) (by decide) h
  have h := raw_advance Raw112.raw769960 (by decide) (by decide) h
  have h := raw_advance Raw112.raw770472 (by decide) (by decide) h
  have h := raw_advance Raw112.raw770984 (by decide) (by decide) h
  have h := raw_advance Raw112.raw771496 (by decide) (by decide) h
  have h := raw_advance Raw112.raw772008 (by decide) (by decide) h
  have h := raw_advance Raw112.raw772520 (by decide) (by decide) h
  have h := raw_advance Raw112.raw773032 (by decide) (by decide) h
  have h := raw_advance Raw112.raw773544 (by decide) (by decide) h
  have h := raw_advance Raw112.raw774056 (by decide) (by decide) h
  have h := raw_advance Raw112.raw774568 (by decide) (by decide) h
  have h := raw_advance Raw112.raw775080 (by decide) (by decide) h
  have h := raw_advance Raw112.raw775592 (by decide) (by decide) h
  have h := raw_advance Raw112.raw776104 (by decide) (by decide) h
  have h := raw_advance Raw112.raw776616 (by decide) (by decide) h
  have h := raw_advance Raw112.raw777128 (by decide) (by decide) h
  have h := raw_advance Raw112.raw777640 (by decide) (by decide) h
  have h := raw_advance Raw112.raw778152 (by decide) (by decide) h
  have h := raw_advance Raw112.raw778664 (by decide) (by decide) h
  have h := raw_advance Raw112.raw779176 (by decide) (by decide) h
  have h := raw_advance Raw112.raw779688 (by decide) (by decide) h
  have h := raw_advance Raw112.raw780200 (by decide) (by decide) h
  have h := raw_advance Raw112.raw780712 (by decide) (by decide) h
  exact h
theorem partial781224 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 781224) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger781224 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
