import Pass112.Band764840
import Pass112.Transport
import Pass112.Data781224
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger797608 : FineValid 797608 ⟨41312235286216416,41312235798527387,13589372480431573580,13589372566156596925,561441442751452469519248949919401640,true⟩ := by
  have h := ledger781224
  have h := raw_advance Raw112.raw781224 (by decide) (by decide) h
  have h := raw_advance Raw112.raw781736 (by decide) (by decide) h
  have h := raw_advance Raw112.raw782248 (by decide) (by decide) h
  have h := raw_advance Raw112.raw782760 (by decide) (by decide) h
  have h := raw_advance Raw112.raw783272 (by decide) (by decide) h
  have h := raw_advance Raw112.raw783784 (by decide) (by decide) h
  have h := raw_advance Raw112.raw784296 (by decide) (by decide) h
  have h := raw_advance Raw112.raw784808 (by decide) (by decide) h
  have h := raw_advance Raw112.raw785320 (by decide) (by decide) h
  have h := raw_advance Raw112.raw785832 (by decide) (by decide) h
  have h := raw_advance Raw112.raw786344 (by decide) (by decide) h
  have h := raw_advance Raw112.raw786856 (by decide) (by decide) h
  have h := raw_advance Raw112.raw787368 (by decide) (by decide) h
  have h := raw_advance Raw112.raw787880 (by decide) (by decide) h
  have h := raw_advance Raw112.raw788392 (by decide) (by decide) h
  have h := raw_advance Raw112.raw788904 (by decide) (by decide) h
  have h := raw_advance Raw112.raw789416 (by decide) (by decide) h
  have h := raw_advance Raw112.raw789928 (by decide) (by decide) h
  have h := raw_advance Raw112.raw790440 (by decide) (by decide) h
  have h := raw_advance Raw112.raw790952 (by decide) (by decide) h
  have h := raw_advance Raw112.raw791464 (by decide) (by decide) h
  have h := raw_advance Raw112.raw791976 (by decide) (by decide) h
  have h := raw_advance Raw112.raw792488 (by decide) (by decide) h
  have h := raw_advance Raw112.raw793000 (by decide) (by decide) h
  have h := raw_advance Raw112.raw793512 (by decide) (by decide) h
  have h := raw_advance Raw112.raw794024 (by decide) (by decide) h
  have h := raw_advance Raw112.raw794536 (by decide) (by decide) h
  have h := raw_advance Raw112.raw795048 (by decide) (by decide) h
  have h := raw_advance Raw112.raw795560 (by decide) (by decide) h
  have h := raw_advance Raw112.raw796072 (by decide) (by decide) h
  have h := raw_advance Raw112.raw796584 (by decide) (by decide) h
  have h := raw_advance Raw112.raw797096 (by decide) (by decide) h
  exact h
theorem partial797608 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 797608) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger797608 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
