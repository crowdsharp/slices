import Pass112.Band846760
import Pass112.Transport
import Pass112.Data863144
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger879528 : FineValid 879528 ⟨41017372948954532,41017373457614904,13687140631685066373,13687140717410729967,561441442751452469519248949919401640,true⟩ := by
  have h := ledger863144
  have h := raw_advance Raw112.raw863144 (by decide) (by decide) h
  have h := raw_advance Raw112.raw863656 (by decide) (by decide) h
  have h := raw_advance Raw112.raw864168 (by decide) (by decide) h
  have h := raw_advance Raw112.raw864680 (by decide) (by decide) h
  have h := raw_advance Raw112.raw865192 (by decide) (by decide) h
  have h := raw_advance Raw112.raw865704 (by decide) (by decide) h
  have h := raw_advance Raw112.raw866216 (by decide) (by decide) h
  have h := raw_advance Raw112.raw866728 (by decide) (by decide) h
  have h := raw_advance Raw112.raw867240 (by decide) (by decide) h
  have h := raw_advance Raw112.raw867752 (by decide) (by decide) h
  have h := raw_advance Raw112.raw868264 (by decide) (by decide) h
  have h := raw_advance Raw112.raw868776 (by decide) (by decide) h
  have h := raw_advance Raw112.raw869288 (by decide) (by decide) h
  have h := raw_advance Raw112.raw869800 (by decide) (by decide) h
  have h := raw_advance Raw112.raw870312 (by decide) (by decide) h
  have h := raw_advance Raw112.raw870824 (by decide) (by decide) h
  have h := raw_advance Raw112.raw871336 (by decide) (by decide) h
  have h := raw_advance Raw112.raw871848 (by decide) (by decide) h
  have h := raw_advance Raw112.raw872360 (by decide) (by decide) h
  have h := raw_advance Raw112.raw872872 (by decide) (by decide) h
  have h := raw_advance Raw112.raw873384 (by decide) (by decide) h
  have h := raw_advance Raw112.raw873896 (by decide) (by decide) h
  have h := raw_advance Raw112.raw874408 (by decide) (by decide) h
  have h := raw_advance Raw112.raw874920 (by decide) (by decide) h
  have h := raw_advance Raw112.raw875432 (by decide) (by decide) h
  have h := raw_advance Raw112.raw875944 (by decide) (by decide) h
  have h := raw_advance Raw112.raw876456 (by decide) (by decide) h
  have h := raw_advance Raw112.raw876968 (by decide) (by decide) h
  have h := raw_advance Raw112.raw877480 (by decide) (by decide) h
  have h := raw_advance Raw112.raw877992 (by decide) (by decide) h
  have h := raw_advance Raw112.raw878504 (by decide) (by decide) h
  have h := raw_advance Raw112.raw879016 (by decide) (by decide) h
  exact h
theorem partial879528 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 879528) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger879528 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
