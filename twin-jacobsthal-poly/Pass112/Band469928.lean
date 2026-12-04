import Pass112.Band453544
import Pass112.Transport
import Pass112.Data469928
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger486312 : FineValid 486312 ⟨42874406831590663,42874407363250370,13094605624978367891,13094605710697766895,561441442751452469519248949919401640,true⟩ := by
  have h := ledger469928
  have h := raw_advance Raw112.raw469928 (by decide) (by decide) h
  have h := raw_advance Raw112.raw470440 (by decide) (by decide) h
  have h := raw_advance Raw112.raw470952 (by decide) (by decide) h
  have h := raw_advance Raw112.raw471464 (by decide) (by decide) h
  have h := raw_advance Raw112.raw471976 (by decide) (by decide) h
  have h := raw_advance Raw112.raw472488 (by decide) (by decide) h
  have h := raw_advance Raw112.raw473000 (by decide) (by decide) h
  have h := raw_advance Raw112.raw473512 (by decide) (by decide) h
  have h := raw_advance Raw112.raw474024 (by decide) (by decide) h
  have h := raw_advance Raw112.raw474536 (by decide) (by decide) h
  have h := raw_advance Raw112.raw475048 (by decide) (by decide) h
  have h := raw_advance Raw112.raw475560 (by decide) (by decide) h
  have h := raw_advance Raw112.raw476072 (by decide) (by decide) h
  have h := raw_advance Raw112.raw476584 (by decide) (by decide) h
  have h := raw_advance Raw112.raw477096 (by decide) (by decide) h
  have h := raw_advance Raw112.raw477608 (by decide) (by decide) h
  have h := raw_advance Raw112.raw478120 (by decide) (by decide) h
  have h := raw_advance Raw112.raw478632 (by decide) (by decide) h
  have h := raw_advance Raw112.raw479144 (by decide) (by decide) h
  have h := raw_advance Raw112.raw479656 (by decide) (by decide) h
  have h := raw_advance Raw112.raw480168 (by decide) (by decide) h
  have h := raw_advance Raw112.raw480680 (by decide) (by decide) h
  have h := raw_advance Raw112.raw481192 (by decide) (by decide) h
  have h := raw_advance Raw112.raw481704 (by decide) (by decide) h
  have h := raw_advance Raw112.raw482216 (by decide) (by decide) h
  have h := raw_advance Raw112.raw482728 (by decide) (by decide) h
  have h := raw_advance Raw112.raw483240 (by decide) (by decide) h
  have h := raw_advance Raw112.raw483752 (by decide) (by decide) h
  have h := raw_advance Raw112.raw484264 (by decide) (by decide) h
  have h := raw_advance Raw112.raw484776 (by decide) (by decide) h
  have h := raw_advance Raw112.raw485288 (by decide) (by decide) h
  have h := raw_advance Raw112.raw485800 (by decide) (by decide) h
  exact h
theorem partial486312 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 486312) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger486312 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
