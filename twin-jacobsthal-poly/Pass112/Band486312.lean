import Pass112.Band469928
import Pass112.Transport
import Pass112.Data486312
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger502696 : FineValid 502696 ⟨42764401988033308,42764402518330154,13127740845381750792,13127740931101708452,561441442751452469519248949919401640,true⟩ := by
  have h := ledger486312
  have h := raw_advance Raw112.raw486312 (by decide) (by decide) h
  have h := raw_advance Raw112.raw486824 (by decide) (by decide) h
  have h := raw_advance Raw112.raw487336 (by decide) (by decide) h
  have h := raw_advance Raw112.raw487848 (by decide) (by decide) h
  have h := raw_advance Raw112.raw488360 (by decide) (by decide) h
  have h := raw_advance Raw112.raw488872 (by decide) (by decide) h
  have h := raw_advance Raw112.raw489384 (by decide) (by decide) h
  have h := raw_advance Raw112.raw489896 (by decide) (by decide) h
  have h := raw_advance Raw112.raw490408 (by decide) (by decide) h
  have h := raw_advance Raw112.raw490920 (by decide) (by decide) h
  have h := raw_advance Raw112.raw491432 (by decide) (by decide) h
  have h := raw_advance Raw112.raw491944 (by decide) (by decide) h
  have h := raw_advance Raw112.raw492456 (by decide) (by decide) h
  have h := raw_advance Raw112.raw492968 (by decide) (by decide) h
  have h := raw_advance Raw112.raw493480 (by decide) (by decide) h
  have h := raw_advance Raw112.raw493992 (by decide) (by decide) h
  have h := raw_advance Raw112.raw494504 (by decide) (by decide) h
  have h := raw_advance Raw112.raw495016 (by decide) (by decide) h
  have h := raw_advance Raw112.raw495528 (by decide) (by decide) h
  have h := raw_advance Raw112.raw496040 (by decide) (by decide) h
  have h := raw_advance Raw112.raw496552 (by decide) (by decide) h
  have h := raw_advance Raw112.raw497064 (by decide) (by decide) h
  have h := raw_advance Raw112.raw497576 (by decide) (by decide) h
  have h := raw_advance Raw112.raw498088 (by decide) (by decide) h
  have h := raw_advance Raw112.raw498600 (by decide) (by decide) h
  have h := raw_advance Raw112.raw499112 (by decide) (by decide) h
  have h := raw_advance Raw112.raw499624 (by decide) (by decide) h
  have h := raw_advance Raw112.raw500136 (by decide) (by decide) h
  have h := raw_advance Raw112.raw500648 (by decide) (by decide) h
  have h := raw_advance Raw112.raw501160 (by decide) (by decide) h
  have h := raw_advance Raw112.raw501672 (by decide) (by decide) h
  have h := raw_advance Raw112.raw502184 (by decide) (by decide) h
  exact h
theorem partial502696 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 502696) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger502696 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
