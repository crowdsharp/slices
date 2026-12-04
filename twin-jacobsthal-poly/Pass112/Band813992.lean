import Pass112.Band797608
import Pass112.Transport
import Pass112.Data813992
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger830376 : FineValid 830376 ⟨41190298381574722,41190298892375947,13629633842003674002,13629633927728973258,561441442751452469519248949919401640,true⟩ := by
  have h := ledger813992
  have h := raw_advance Raw112.raw813992 (by decide) (by decide) h
  have h := raw_advance Raw112.raw814504 (by decide) (by decide) h
  have h := raw_advance Raw112.raw815016 (by decide) (by decide) h
  have h := raw_advance Raw112.raw815528 (by decide) (by decide) h
  have h := raw_advance Raw112.raw816040 (by decide) (by decide) h
  have h := raw_advance Raw112.raw816552 (by decide) (by decide) h
  have h := raw_advance Raw112.raw817064 (by decide) (by decide) h
  have h := raw_advance Raw112.raw817576 (by decide) (by decide) h
  have h := raw_advance Raw112.raw818088 (by decide) (by decide) h
  have h := raw_advance Raw112.raw818600 (by decide) (by decide) h
  have h := raw_advance Raw112.raw819112 (by decide) (by decide) h
  have h := raw_advance Raw112.raw819624 (by decide) (by decide) h
  have h := raw_advance Raw112.raw820136 (by decide) (by decide) h
  have h := raw_advance Raw112.raw820648 (by decide) (by decide) h
  have h := raw_advance Raw112.raw821160 (by decide) (by decide) h
  have h := raw_advance Raw112.raw821672 (by decide) (by decide) h
  have h := raw_advance Raw112.raw822184 (by decide) (by decide) h
  have h := raw_advance Raw112.raw822696 (by decide) (by decide) h
  have h := raw_advance Raw112.raw823208 (by decide) (by decide) h
  have h := raw_advance Raw112.raw823720 (by decide) (by decide) h
  have h := raw_advance Raw112.raw824232 (by decide) (by decide) h
  have h := raw_advance Raw112.raw824744 (by decide) (by decide) h
  have h := raw_advance Raw112.raw825256 (by decide) (by decide) h
  have h := raw_advance Raw112.raw825768 (by decide) (by decide) h
  have h := raw_advance Raw112.raw826280 (by decide) (by decide) h
  have h := raw_advance Raw112.raw826792 (by decide) (by decide) h
  have h := raw_advance Raw112.raw827304 (by decide) (by decide) h
  have h := raw_advance Raw112.raw827816 (by decide) (by decide) h
  have h := raw_advance Raw112.raw828328 (by decide) (by decide) h
  have h := raw_advance Raw112.raw828840 (by decide) (by decide) h
  have h := raw_advance Raw112.raw829352 (by decide) (by decide) h
  have h := raw_advance Raw112.raw829864 (by decide) (by decide) h
  exact h
theorem partial830376 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 830376) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger830376 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
