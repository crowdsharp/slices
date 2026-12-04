import Pass112.Band617384
import Pass112.Transport
import Pass112.Data633768
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger650152 : FineValid 650152 ⟨41943881654279468,41943882174412435,13384961413450754198,13384961499174042280,561441442751452469519248949919401640,true⟩ := by
  have h := ledger633768
  have h := raw_advance Raw112.raw633768 (by decide) (by decide) h
  have h := raw_advance Raw112.raw634280 (by decide) (by decide) h
  have h := raw_advance Raw112.raw634792 (by decide) (by decide) h
  have h := raw_advance Raw112.raw635304 (by decide) (by decide) h
  have h := raw_advance Raw112.raw635816 (by decide) (by decide) h
  have h := raw_advance Raw112.raw636328 (by decide) (by decide) h
  have h := raw_advance Raw112.raw636840 (by decide) (by decide) h
  have h := raw_advance Raw112.raw637352 (by decide) (by decide) h
  have h := raw_advance Raw112.raw637864 (by decide) (by decide) h
  have h := raw_advance Raw112.raw638376 (by decide) (by decide) h
  have h := raw_advance Raw112.raw638888 (by decide) (by decide) h
  have h := raw_advance Raw112.raw639400 (by decide) (by decide) h
  have h := raw_advance Raw112.raw639912 (by decide) (by decide) h
  have h := raw_advance Raw112.raw640424 (by decide) (by decide) h
  have h := raw_advance Raw112.raw640936 (by decide) (by decide) h
  have h := raw_advance Raw112.raw641448 (by decide) (by decide) h
  have h := raw_advance Raw112.raw641960 (by decide) (by decide) h
  have h := raw_advance Raw112.raw642472 (by decide) (by decide) h
  have h := raw_advance Raw112.raw642984 (by decide) (by decide) h
  have h := raw_advance Raw112.raw643496 (by decide) (by decide) h
  have h := raw_advance Raw112.raw644008 (by decide) (by decide) h
  have h := raw_advance Raw112.raw644520 (by decide) (by decide) h
  have h := raw_advance Raw112.raw645032 (by decide) (by decide) h
  have h := raw_advance Raw112.raw645544 (by decide) (by decide) h
  have h := raw_advance Raw112.raw646056 (by decide) (by decide) h
  have h := raw_advance Raw112.raw646568 (by decide) (by decide) h
  have h := raw_advance Raw112.raw647080 (by decide) (by decide) h
  have h := raw_advance Raw112.raw647592 (by decide) (by decide) h
  have h := raw_advance Raw112.raw648104 (by decide) (by decide) h
  have h := raw_advance Raw112.raw648616 (by decide) (by decide) h
  have h := raw_advance Raw112.raw649128 (by decide) (by decide) h
  have h := raw_advance Raw112.raw649640 (by decide) (by decide) h
  exact h
theorem partial650152 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 650152) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger650152 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
