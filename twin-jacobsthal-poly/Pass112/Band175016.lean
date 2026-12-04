import Pass112.Band158632
import Pass112.Transport
import Pass112.Data175016
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger191400 : FineValid 191400 ⟨46157406527983302,46157407100329110,12162120710793145220,12162120796466111457,561423567226492522518691587880723930,true⟩ := by
  have h := ledger175016
  have h := raw_advance Raw112.raw175016 (by decide) (by decide) h
  have h := raw_advance Raw112.raw175528 (by decide) (by decide) h
  have h := raw_advance Raw112.raw176040 (by decide) (by decide) h
  have h := raw_advance Raw112.raw176552 (by decide) (by decide) h
  have h := raw_advance Raw112.raw177064 (by decide) (by decide) h
  have h := raw_advance Raw112.raw177576 (by decide) (by decide) h
  have h := raw_advance Raw112.raw178088 (by decide) (by decide) h
  have h := raw_advance Raw112.raw178600 (by decide) (by decide) h
  have h := raw_advance Raw112.raw179112 (by decide) (by decide) h
  have h := raw_advance Raw112.raw179624 (by decide) (by decide) h
  have h := raw_advance Raw112.raw180136 (by decide) (by decide) h
  have h := raw_advance Raw112.raw180648 (by decide) (by decide) h
  have h := raw_advance Raw112.raw181160 (by decide) (by decide) h
  have h := raw_advance Raw112.raw181672 (by decide) (by decide) h
  have h := raw_advance Raw112.raw182184 (by decide) (by decide) h
  have h := raw_advance Raw112.raw182696 (by decide) (by decide) h
  have h := raw_advance Raw112.raw183208 (by decide) (by decide) h
  have h := raw_advance Raw112.raw183720 (by decide) (by decide) h
  have h := raw_advance Raw112.raw184232 (by decide) (by decide) h
  have h := raw_advance Raw112.raw184744 (by decide) (by decide) h
  have h := raw_advance Raw112.raw185256 (by decide) (by decide) h
  have h := raw_advance Raw112.raw185768 (by decide) (by decide) h
  have h := raw_advance Raw112.raw186280 (by decide) (by decide) h
  have h := raw_advance Raw112.raw186792 (by decide) (by decide) h
  have h := raw_advance Raw112.raw187304 (by decide) (by decide) h
  have h := raw_advance Raw112.raw187816 (by decide) (by decide) h
  have h := raw_advance Raw112.raw188328 (by decide) (by decide) h
  have h := raw_advance Raw112.raw188840 (by decide) (by decide) h
  have h := raw_advance Raw112.raw189352 (by decide) (by decide) h
  have h := raw_advance Raw112.raw189864 (by decide) (by decide) h
  have h := raw_advance Raw112.raw190376 (by decide) (by decide) h
  have h := raw_advance Raw112.raw190888 (by decide) (by decide) h
  exact h
theorem partial191400 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 191400) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger191400 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
