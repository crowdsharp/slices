import Pass112.Band666536
import Pass112.Transport
import Pass112.Data682920
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger699304 : FineValid 699304 ⟨41716943007707085,41716943525029475,13457840786443758320,13457840872167737359,561441442751452469519248949919401640,true⟩ := by
  have h := ledger682920
  have h := raw_advance Raw112.raw682920 (by decide) (by decide) h
  have h := raw_advance Raw112.raw683432 (by decide) (by decide) h
  have h := raw_advance Raw112.raw683944 (by decide) (by decide) h
  have h := raw_advance Raw112.raw684456 (by decide) (by decide) h
  have h := raw_advance Raw112.raw684968 (by decide) (by decide) h
  have h := raw_advance Raw112.raw685480 (by decide) (by decide) h
  have h := raw_advance Raw112.raw685992 (by decide) (by decide) h
  have h := raw_advance Raw112.raw686504 (by decide) (by decide) h
  have h := raw_advance Raw112.raw687016 (by decide) (by decide) h
  have h := raw_advance Raw112.raw687528 (by decide) (by decide) h
  have h := raw_advance Raw112.raw688040 (by decide) (by decide) h
  have h := raw_advance Raw112.raw688552 (by decide) (by decide) h
  have h := raw_advance Raw112.raw689064 (by decide) (by decide) h
  have h := raw_advance Raw112.raw689576 (by decide) (by decide) h
  have h := raw_advance Raw112.raw690088 (by decide) (by decide) h
  have h := raw_advance Raw112.raw690600 (by decide) (by decide) h
  have h := raw_advance Raw112.raw691112 (by decide) (by decide) h
  have h := raw_advance Raw112.raw691624 (by decide) (by decide) h
  have h := raw_advance Raw112.raw692136 (by decide) (by decide) h
  have h := raw_advance Raw112.raw692648 (by decide) (by decide) h
  have h := raw_advance Raw112.raw693160 (by decide) (by decide) h
  have h := raw_advance Raw112.raw693672 (by decide) (by decide) h
  have h := raw_advance Raw112.raw694184 (by decide) (by decide) h
  have h := raw_advance Raw112.raw694696 (by decide) (by decide) h
  have h := raw_advance Raw112.raw695208 (by decide) (by decide) h
  have h := raw_advance Raw112.raw695720 (by decide) (by decide) h
  have h := raw_advance Raw112.raw696232 (by decide) (by decide) h
  have h := raw_advance Raw112.raw696744 (by decide) (by decide) h
  have h := raw_advance Raw112.raw697256 (by decide) (by decide) h
  have h := raw_advance Raw112.raw697768 (by decide) (by decide) h
  have h := raw_advance Raw112.raw698280 (by decide) (by decide) h
  have h := raw_advance Raw112.raw698792 (by decide) (by decide) h
  exact h
theorem partial699304 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 699304) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger699304 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
