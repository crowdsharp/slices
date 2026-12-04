import Pass112.Band355240
import Pass112.Transport
import Pass112.Data371624
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger388008 : FineValid 388008 ⟨43626001210825763,43626001751797824,12868781189717510586,12868781275431983323,561440948034545674305153985519990624,true⟩ := by
  have h := ledger371624
  have h := raw_advance Raw112.raw371624 (by decide) (by decide) h
  have h := raw_advance Raw112.raw372136 (by decide) (by decide) h
  have h := raw_advance Raw112.raw372648 (by decide) (by decide) h
  have h := raw_advance Raw112.raw373160 (by decide) (by decide) h
  have h := raw_advance Raw112.raw373672 (by decide) (by decide) h
  have h := raw_advance Raw112.raw374184 (by decide) (by decide) h
  have h := raw_advance Raw112.raw374696 (by decide) (by decide) h
  have h := raw_advance Raw112.raw375208 (by decide) (by decide) h
  have h := raw_advance Raw112.raw375720 (by decide) (by decide) h
  have h := raw_advance Raw112.raw376232 (by decide) (by decide) h
  have h := raw_advance Raw112.raw376744 (by decide) (by decide) h
  have h := raw_advance Raw112.raw377256 (by decide) (by decide) h
  have h := raw_advance Raw112.raw377768 (by decide) (by decide) h
  have h := raw_advance Raw112.raw378280 (by decide) (by decide) h
  have h := raw_advance Raw112.raw378792 (by decide) (by decide) h
  have h := raw_advance Raw112.raw379304 (by decide) (by decide) h
  have h := raw_advance Raw112.raw379816 (by decide) (by decide) h
  have h := raw_advance Raw112.raw380328 (by decide) (by decide) h
  have h := raw_advance Raw112.raw380840 (by decide) (by decide) h
  have h := raw_advance Raw112.raw381352 (by decide) (by decide) h
  have h := raw_advance Raw112.raw381864 (by decide) (by decide) h
  have h := raw_advance Raw112.raw382376 (by decide) (by decide) h
  have h := raw_advance Raw112.raw382888 (by decide) (by decide) h
  have h := raw_advance Raw112.raw383400 (by decide) (by decide) h
  have h := raw_advance Raw112.raw383912 (by decide) (by decide) h
  have h := raw_advance Raw112.raw384424 (by decide) (by decide) h
  have h := raw_advance Raw112.raw384936 (by decide) (by decide) h
  have h := raw_advance Raw112.raw385448 (by decide) (by decide) h
  have h := raw_advance Raw112.raw385960 (by decide) (by decide) h
  have h := raw_advance Raw112.raw386472 (by decide) (by decide) h
  have h := raw_advance Raw112.raw386984 (by decide) (by decide) h
  have h := raw_advance Raw112.raw387496 (by decide) (by decide) h
  exact h
theorem partial388008 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 388008) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger388008 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
