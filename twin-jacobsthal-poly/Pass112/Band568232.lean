import Pass112.Band551848
import Pass112.Transport
import Pass112.Data568232
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger584616 : FineValid 584616 ⟨42279011001312430,42279011525596351,13278710453189572121,13278710538911674371,561441442751452469519248949919401640,true⟩ := by
  have h := ledger568232
  have h := raw_advance Raw112.raw568232 (by decide) (by decide) h
  have h := raw_advance Raw112.raw568744 (by decide) (by decide) h
  have h := raw_advance Raw112.raw569256 (by decide) (by decide) h
  have h := raw_advance Raw112.raw569768 (by decide) (by decide) h
  have h := raw_advance Raw112.raw570280 (by decide) (by decide) h
  have h := raw_advance Raw112.raw570792 (by decide) (by decide) h
  have h := raw_advance Raw112.raw571304 (by decide) (by decide) h
  have h := raw_advance Raw112.raw571816 (by decide) (by decide) h
  have h := raw_advance Raw112.raw572328 (by decide) (by decide) h
  have h := raw_advance Raw112.raw572840 (by decide) (by decide) h
  have h := raw_advance Raw112.raw573352 (by decide) (by decide) h
  have h := raw_advance Raw112.raw573864 (by decide) (by decide) h
  have h := raw_advance Raw112.raw574376 (by decide) (by decide) h
  have h := raw_advance Raw112.raw574888 (by decide) (by decide) h
  have h := raw_advance Raw112.raw575400 (by decide) (by decide) h
  have h := raw_advance Raw112.raw575912 (by decide) (by decide) h
  have h := raw_advance Raw112.raw576424 (by decide) (by decide) h
  have h := raw_advance Raw112.raw576936 (by decide) (by decide) h
  have h := raw_advance Raw112.raw577448 (by decide) (by decide) h
  have h := raw_advance Raw112.raw577960 (by decide) (by decide) h
  have h := raw_advance Raw112.raw578472 (by decide) (by decide) h
  have h := raw_advance Raw112.raw578984 (by decide) (by decide) h
  have h := raw_advance Raw112.raw579496 (by decide) (by decide) h
  have h := raw_advance Raw112.raw580008 (by decide) (by decide) h
  have h := raw_advance Raw112.raw580520 (by decide) (by decide) h
  have h := raw_advance Raw112.raw581032 (by decide) (by decide) h
  have h := raw_advance Raw112.raw581544 (by decide) (by decide) h
  have h := raw_advance Raw112.raw582056 (by decide) (by decide) h
  have h := raw_advance Raw112.raw582568 (by decide) (by decide) h
  have h := raw_advance Raw112.raw583080 (by decide) (by decide) h
  have h := raw_advance Raw112.raw583592 (by decide) (by decide) h
  have h := raw_advance Raw112.raw584104 (by decide) (by decide) h
  exact h
theorem partial584616 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 584616) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger584616 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
