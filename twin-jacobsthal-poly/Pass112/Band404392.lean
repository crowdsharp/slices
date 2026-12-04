import Pass112.Band388008
import Pass112.Transport
import Pass112.Data404392
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger420776 : FineValid 420776 ⟨43352638856426807,43352639394011710,12949855857325374177,12949855943041868034,561440948034545674305153985519990624,true⟩ := by
  have h := ledger404392
  have h := raw_advance Raw112.raw404392 (by decide) (by decide) h
  have h := raw_advance Raw112.raw404904 (by decide) (by decide) h
  have h := raw_advance Raw112.raw405416 (by decide) (by decide) h
  have h := raw_advance Raw112.raw405928 (by decide) (by decide) h
  have h := raw_advance Raw112.raw406440 (by decide) (by decide) h
  have h := raw_advance Raw112.raw406952 (by decide) (by decide) h
  have h := raw_advance Raw112.raw407464 (by decide) (by decide) h
  have h := raw_advance Raw112.raw407976 (by decide) (by decide) h
  have h := raw_advance Raw112.raw408488 (by decide) (by decide) h
  have h := raw_advance Raw112.raw409000 (by decide) (by decide) h
  have h := raw_advance Raw112.raw409512 (by decide) (by decide) h
  have h := raw_advance Raw112.raw410024 (by decide) (by decide) h
  have h := raw_advance Raw112.raw410536 (by decide) (by decide) h
  have h := raw_advance Raw112.raw411048 (by decide) (by decide) h
  have h := raw_advance Raw112.raw411560 (by decide) (by decide) h
  have h := raw_advance Raw112.raw412072 (by decide) (by decide) h
  have h := raw_advance Raw112.raw412584 (by decide) (by decide) h
  have h := raw_advance Raw112.raw413096 (by decide) (by decide) h
  have h := raw_advance Raw112.raw413608 (by decide) (by decide) h
  have h := raw_advance Raw112.raw414120 (by decide) (by decide) h
  have h := raw_advance Raw112.raw414632 (by decide) (by decide) h
  have h := raw_advance Raw112.raw415144 (by decide) (by decide) h
  have h := raw_advance Raw112.raw415656 (by decide) (by decide) h
  have h := raw_advance Raw112.raw416168 (by decide) (by decide) h
  have h := raw_advance Raw112.raw416680 (by decide) (by decide) h
  have h := raw_advance Raw112.raw417192 (by decide) (by decide) h
  have h := raw_advance Raw112.raw417704 (by decide) (by decide) h
  have h := raw_advance Raw112.raw418216 (by decide) (by decide) h
  have h := raw_advance Raw112.raw418728 (by decide) (by decide) h
  have h := raw_advance Raw112.raw419240 (by decide) (by decide) h
  have h := raw_advance Raw112.raw419752 (by decide) (by decide) h
  have h := raw_advance Raw112.raw420264 (by decide) (by decide) h
  exact h
theorem partial420776 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 420776) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger420776 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
