import Pass112.Band830376
import Pass112.Transport
import Pass112.Data846760
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger863144 : FineValid 863144 ⟨41073903310247027,41073903819607231,13668336768698981174,13668336854424529307,561441442751452469519248949919401640,true⟩ := by
  have h := ledger846760
  have h := raw_advance Raw112.raw846760 (by decide) (by decide) h
  have h := raw_advance Raw112.raw847272 (by decide) (by decide) h
  have h := raw_advance Raw112.raw847784 (by decide) (by decide) h
  have h := raw_advance Raw112.raw848296 (by decide) (by decide) h
  have h := raw_advance Raw112.raw848808 (by decide) (by decide) h
  have h := raw_advance Raw112.raw849320 (by decide) (by decide) h
  have h := raw_advance Raw112.raw849832 (by decide) (by decide) h
  have h := raw_advance Raw112.raw850344 (by decide) (by decide) h
  have h := raw_advance Raw112.raw850856 (by decide) (by decide) h
  have h := raw_advance Raw112.raw851368 (by decide) (by decide) h
  have h := raw_advance Raw112.raw851880 (by decide) (by decide) h
  have h := raw_advance Raw112.raw852392 (by decide) (by decide) h
  have h := raw_advance Raw112.raw852904 (by decide) (by decide) h
  have h := raw_advance Raw112.raw853416 (by decide) (by decide) h
  have h := raw_advance Raw112.raw853928 (by decide) (by decide) h
  have h := raw_advance Raw112.raw854440 (by decide) (by decide) h
  have h := raw_advance Raw112.raw854952 (by decide) (by decide) h
  have h := raw_advance Raw112.raw855464 (by decide) (by decide) h
  have h := raw_advance Raw112.raw855976 (by decide) (by decide) h
  have h := raw_advance Raw112.raw856488 (by decide) (by decide) h
  have h := raw_advance Raw112.raw857000 (by decide) (by decide) h
  have h := raw_advance Raw112.raw857512 (by decide) (by decide) h
  have h := raw_advance Raw112.raw858024 (by decide) (by decide) h
  have h := raw_advance Raw112.raw858536 (by decide) (by decide) h
  have h := raw_advance Raw112.raw859048 (by decide) (by decide) h
  have h := raw_advance Raw112.raw859560 (by decide) (by decide) h
  have h := raw_advance Raw112.raw860072 (by decide) (by decide) h
  have h := raw_advance Raw112.raw860584 (by decide) (by decide) h
  have h := raw_advance Raw112.raw861096 (by decide) (by decide) h
  have h := raw_advance Raw112.raw861608 (by decide) (by decide) h
  have h := raw_advance Raw112.raw862120 (by decide) (by decide) h
  have h := raw_advance Raw112.raw862632 (by decide) (by decide) h
  exact h
theorem partial863144 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 863144) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger863144 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
