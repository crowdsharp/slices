import Pass112.Band601000
import Pass112.Transport
import Pass112.Data617384
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger633768 : FineValid 633768 ⟨42023667616073149,42023668137194306,13359438188614045210,13359438274337069077,561441442751452469519248949919401640,true⟩ := by
  have h := ledger617384
  have h := raw_advance Raw112.raw617384 (by decide) (by decide) h
  have h := raw_advance Raw112.raw617896 (by decide) (by decide) h
  have h := raw_advance Raw112.raw618408 (by decide) (by decide) h
  have h := raw_advance Raw112.raw618920 (by decide) (by decide) h
  have h := raw_advance Raw112.raw619432 (by decide) (by decide) h
  have h := raw_advance Raw112.raw619944 (by decide) (by decide) h
  have h := raw_advance Raw112.raw620456 (by decide) (by decide) h
  have h := raw_advance Raw112.raw620968 (by decide) (by decide) h
  have h := raw_advance Raw112.raw621480 (by decide) (by decide) h
  have h := raw_advance Raw112.raw621992 (by decide) (by decide) h
  have h := raw_advance Raw112.raw622504 (by decide) (by decide) h
  have h := raw_advance Raw112.raw623016 (by decide) (by decide) h
  have h := raw_advance Raw112.raw623528 (by decide) (by decide) h
  have h := raw_advance Raw112.raw624040 (by decide) (by decide) h
  have h := raw_advance Raw112.raw624552 (by decide) (by decide) h
  have h := raw_advance Raw112.raw625064 (by decide) (by decide) h
  have h := raw_advance Raw112.raw625576 (by decide) (by decide) h
  have h := raw_advance Raw112.raw626088 (by decide) (by decide) h
  have h := raw_advance Raw112.raw626600 (by decide) (by decide) h
  have h := raw_advance Raw112.raw627112 (by decide) (by decide) h
  have h := raw_advance Raw112.raw627624 (by decide) (by decide) h
  have h := raw_advance Raw112.raw628136 (by decide) (by decide) h
  have h := raw_advance Raw112.raw628648 (by decide) (by decide) h
  have h := raw_advance Raw112.raw629160 (by decide) (by decide) h
  have h := raw_advance Raw112.raw629672 (by decide) (by decide) h
  have h := raw_advance Raw112.raw630184 (by decide) (by decide) h
  have h := raw_advance Raw112.raw630696 (by decide) (by decide) h
  have h := raw_advance Raw112.raw631208 (by decide) (by decide) h
  have h := raw_advance Raw112.raw631720 (by decide) (by decide) h
  have h := raw_advance Raw112.raw632232 (by decide) (by decide) h
  have h := raw_advance Raw112.raw632744 (by decide) (by decide) h
  have h := raw_advance Raw112.raw633256 (by decide) (by decide) h
  exact h
theorem partial633768 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 633768) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger633768 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
