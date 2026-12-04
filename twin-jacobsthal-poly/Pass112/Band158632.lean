import Pass112.Band142248
import Pass112.Transport
import Pass112.Data158632
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger175016 : FineValid 175016 ⟨46500345282623394,46500345859220231,12072632630096146824,12072632715758396459,561414719973926094925404667193667642,true⟩ := by
  have h := ledger158632
  have h := raw_advance Raw112.raw158632 (by decide) (by decide) h
  have h := raw_advance Raw112.raw159144 (by decide) (by decide) h
  have h := raw_advance Raw112.raw159656 (by decide) (by decide) h
  have h := raw_advance Raw112.raw160168 (by decide) (by decide) h
  have h := raw_advance Raw112.raw160680 (by decide) (by decide) h
  have h := raw_advance Raw112.raw161192 (by decide) (by decide) h
  have h := raw_advance Raw112.raw161704 (by decide) (by decide) h
  have h := raw_advance Raw112.raw162216 (by decide) (by decide) h
  have h := raw_advance Raw112.raw162728 (by decide) (by decide) h
  have h := raw_advance Raw112.raw163240 (by decide) (by decide) h
  have h := raw_advance Raw112.raw163752 (by decide) (by decide) h
  have h := raw_advance Raw112.raw164264 (by decide) (by decide) h
  have h := raw_advance Raw112.raw164776 (by decide) (by decide) h
  have h := raw_advance Raw112.raw165288 (by decide) (by decide) h
  have h := raw_advance Raw112.raw165800 (by decide) (by decide) h
  have h := raw_advance Raw112.raw166312 (by decide) (by decide) h
  have h := raw_advance Raw112.raw166824 (by decide) (by decide) h
  have h := raw_advance Raw112.raw167336 (by decide) (by decide) h
  have h := raw_advance Raw112.raw167848 (by decide) (by decide) h
  have h := raw_advance Raw112.raw168360 (by decide) (by decide) h
  have h := raw_advance Raw112.raw168872 (by decide) (by decide) h
  have h := raw_advance Raw112.raw169384 (by decide) (by decide) h
  have h := raw_advance Raw112.raw169896 (by decide) (by decide) h
  have h := raw_advance Raw112.raw170408 (by decide) (by decide) h
  have h := raw_advance Raw112.raw170920 (by decide) (by decide) h
  have h := raw_advance Raw112.raw171432 (by decide) (by decide) h
  have h := raw_advance Raw112.raw171944 (by decide) (by decide) h
  have h := raw_advance Raw112.raw172456 (by decide) (by decide) h
  have h := raw_advance Raw112.raw172968 (by decide) (by decide) h
  have h := raw_advance Raw112.raw173480 (by decide) (by decide) h
  have h := raw_advance Raw112.raw173992 (by decide) (by decide) h
  have h := raw_advance Raw112.raw174504 (by decide) (by decide) h
  exact h
theorem partial175016 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 175016) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger175016 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
