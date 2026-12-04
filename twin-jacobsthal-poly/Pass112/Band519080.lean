import Pass112.Band502696
import Pass112.Transport
import Pass112.Data519080
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger535464 : FineValid 535464 ⟨42559743406570299,42559743934331762,13190888892483560033,13190888978204489401,561441442751452469519248949919401640,true⟩ := by
  have h := ledger519080
  have h := raw_advance Raw112.raw519080 (by decide) (by decide) h
  have h := raw_advance Raw112.raw519592 (by decide) (by decide) h
  have h := raw_advance Raw112.raw520104 (by decide) (by decide) h
  have h := raw_advance Raw112.raw520616 (by decide) (by decide) h
  have h := raw_advance Raw112.raw521128 (by decide) (by decide) h
  have h := raw_advance Raw112.raw521640 (by decide) (by decide) h
  have h := raw_advance Raw112.raw522152 (by decide) (by decide) h
  have h := raw_advance Raw112.raw522664 (by decide) (by decide) h
  have h := raw_advance Raw112.raw523176 (by decide) (by decide) h
  have h := raw_advance Raw112.raw523688 (by decide) (by decide) h
  have h := raw_advance Raw112.raw524200 (by decide) (by decide) h
  have h := raw_advance Raw112.raw524712 (by decide) (by decide) h
  have h := raw_advance Raw112.raw525224 (by decide) (by decide) h
  have h := raw_advance Raw112.raw525736 (by decide) (by decide) h
  have h := raw_advance Raw112.raw526248 (by decide) (by decide) h
  have h := raw_advance Raw112.raw526760 (by decide) (by decide) h
  have h := raw_advance Raw112.raw527272 (by decide) (by decide) h
  have h := raw_advance Raw112.raw527784 (by decide) (by decide) h
  have h := raw_advance Raw112.raw528296 (by decide) (by decide) h
  have h := raw_advance Raw112.raw528808 (by decide) (by decide) h
  have h := raw_advance Raw112.raw529320 (by decide) (by decide) h
  have h := raw_advance Raw112.raw529832 (by decide) (by decide) h
  have h := raw_advance Raw112.raw530344 (by decide) (by decide) h
  have h := raw_advance Raw112.raw530856 (by decide) (by decide) h
  have h := raw_advance Raw112.raw531368 (by decide) (by decide) h
  have h := raw_advance Raw112.raw531880 (by decide) (by decide) h
  have h := raw_advance Raw112.raw532392 (by decide) (by decide) h
  have h := raw_advance Raw112.raw532904 (by decide) (by decide) h
  have h := raw_advance Raw112.raw533416 (by decide) (by decide) h
  have h := raw_advance Raw112.raw533928 (by decide) (by decide) h
  have h := raw_advance Raw112.raw534440 (by decide) (by decide) h
  have h := raw_advance Raw112.raw534952 (by decide) (by decide) h
  exact h
theorem partial535464 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 535464) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger535464 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
