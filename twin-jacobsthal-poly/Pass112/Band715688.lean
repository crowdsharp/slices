import Pass112.Band699304
import Pass112.Transport
import Pass112.Data715688
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger732072 : FineValid 732072 ⟨41574926839722624,41574927355286366,13503634101524308269,13503634187248677973,561441442751452469519248949919401640,true⟩ := by
  have h := ledger715688
  have h := raw_advance Raw112.raw715688 (by decide) (by decide) h
  have h := raw_advance Raw112.raw716200 (by decide) (by decide) h
  have h := raw_advance Raw112.raw716712 (by decide) (by decide) h
  have h := raw_advance Raw112.raw717224 (by decide) (by decide) h
  have h := raw_advance Raw112.raw717736 (by decide) (by decide) h
  have h := raw_advance Raw112.raw718248 (by decide) (by decide) h
  have h := raw_advance Raw112.raw718760 (by decide) (by decide) h
  have h := raw_advance Raw112.raw719272 (by decide) (by decide) h
  have h := raw_advance Raw112.raw719784 (by decide) (by decide) h
  have h := raw_advance Raw112.raw720296 (by decide) (by decide) h
  have h := raw_advance Raw112.raw720808 (by decide) (by decide) h
  have h := raw_advance Raw112.raw721320 (by decide) (by decide) h
  have h := raw_advance Raw112.raw721832 (by decide) (by decide) h
  have h := raw_advance Raw112.raw722344 (by decide) (by decide) h
  have h := raw_advance Raw112.raw722856 (by decide) (by decide) h
  have h := raw_advance Raw112.raw723368 (by decide) (by decide) h
  have h := raw_advance Raw112.raw723880 (by decide) (by decide) h
  have h := raw_advance Raw112.raw724392 (by decide) (by decide) h
  have h := raw_advance Raw112.raw724904 (by decide) (by decide) h
  have h := raw_advance Raw112.raw725416 (by decide) (by decide) h
  have h := raw_advance Raw112.raw725928 (by decide) (by decide) h
  have h := raw_advance Raw112.raw726440 (by decide) (by decide) h
  have h := raw_advance Raw112.raw726952 (by decide) (by decide) h
  have h := raw_advance Raw112.raw727464 (by decide) (by decide) h
  have h := raw_advance Raw112.raw727976 (by decide) (by decide) h
  have h := raw_advance Raw112.raw728488 (by decide) (by decide) h
  have h := raw_advance Raw112.raw729000 (by decide) (by decide) h
  have h := raw_advance Raw112.raw729512 (by decide) (by decide) h
  have h := raw_advance Raw112.raw730024 (by decide) (by decide) h
  have h := raw_advance Raw112.raw730536 (by decide) (by decide) h
  have h := raw_advance Raw112.raw731048 (by decide) (by decide) h
  have h := raw_advance Raw112.raw731560 (by decide) (by decide) h
  exact h
theorem partial732072 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 732072) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger732072 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
