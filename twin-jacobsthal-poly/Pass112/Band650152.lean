import Pass112.Band633768
import Pass112.Transport
import Pass112.Data650152
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger666536 : FineValid 666536 ⟨41866101953182811,41866102472352444,13409849383408295538,13409849469131829681,561441442751452469519248949919401640,true⟩ := by
  have h := ledger650152
  have h := raw_advance Raw112.raw650152 (by decide) (by decide) h
  have h := raw_advance Raw112.raw650664 (by decide) (by decide) h
  have h := raw_advance Raw112.raw651176 (by decide) (by decide) h
  have h := raw_advance Raw112.raw651688 (by decide) (by decide) h
  have h := raw_advance Raw112.raw652200 (by decide) (by decide) h
  have h := raw_advance Raw112.raw652712 (by decide) (by decide) h
  have h := raw_advance Raw112.raw653224 (by decide) (by decide) h
  have h := raw_advance Raw112.raw653736 (by decide) (by decide) h
  have h := raw_advance Raw112.raw654248 (by decide) (by decide) h
  have h := raw_advance Raw112.raw654760 (by decide) (by decide) h
  have h := raw_advance Raw112.raw655272 (by decide) (by decide) h
  have h := raw_advance Raw112.raw655784 (by decide) (by decide) h
  have h := raw_advance Raw112.raw656296 (by decide) (by decide) h
  have h := raw_advance Raw112.raw656808 (by decide) (by decide) h
  have h := raw_advance Raw112.raw657320 (by decide) (by decide) h
  have h := raw_advance Raw112.raw657832 (by decide) (by decide) h
  have h := raw_advance Raw112.raw658344 (by decide) (by decide) h
  have h := raw_advance Raw112.raw658856 (by decide) (by decide) h
  have h := raw_advance Raw112.raw659368 (by decide) (by decide) h
  have h := raw_advance Raw112.raw659880 (by decide) (by decide) h
  have h := raw_advance Raw112.raw660392 (by decide) (by decide) h
  have h := raw_advance Raw112.raw660904 (by decide) (by decide) h
  have h := raw_advance Raw112.raw661416 (by decide) (by decide) h
  have h := raw_advance Raw112.raw661928 (by decide) (by decide) h
  have h := raw_advance Raw112.raw662440 (by decide) (by decide) h
  have h := raw_advance Raw112.raw662952 (by decide) (by decide) h
  have h := raw_advance Raw112.raw663464 (by decide) (by decide) h
  have h := raw_advance Raw112.raw663976 (by decide) (by decide) h
  have h := raw_advance Raw112.raw664488 (by decide) (by decide) h
  have h := raw_advance Raw112.raw665000 (by decide) (by decide) h
  have h := raw_advance Raw112.raw665512 (by decide) (by decide) h
  have h := raw_advance Raw112.raw666024 (by decide) (by decide) h
  exact h
theorem partial666536 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 666536) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger666536 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
