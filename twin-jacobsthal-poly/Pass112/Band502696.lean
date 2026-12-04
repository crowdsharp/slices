import Pass112.Band486312
import Pass112.Transport
import Pass112.Data502696
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger519080 : FineValid 519080 ⟨42659981434572654,42659981963575880,13159813245615640377,13159813331336106234,561441442751452469519248949919401640,true⟩ := by
  have h := ledger502696
  have h := raw_advance Raw112.raw502696 (by decide) (by decide) h
  have h := raw_advance Raw112.raw503208 (by decide) (by decide) h
  have h := raw_advance Raw112.raw503720 (by decide) (by decide) h
  have h := raw_advance Raw112.raw504232 (by decide) (by decide) h
  have h := raw_advance Raw112.raw504744 (by decide) (by decide) h
  have h := raw_advance Raw112.raw505256 (by decide) (by decide) h
  have h := raw_advance Raw112.raw505768 (by decide) (by decide) h
  have h := raw_advance Raw112.raw506280 (by decide) (by decide) h
  have h := raw_advance Raw112.raw506792 (by decide) (by decide) h
  have h := raw_advance Raw112.raw507304 (by decide) (by decide) h
  have h := raw_advance Raw112.raw507816 (by decide) (by decide) h
  have h := raw_advance Raw112.raw508328 (by decide) (by decide) h
  have h := raw_advance Raw112.raw508840 (by decide) (by decide) h
  have h := raw_advance Raw112.raw509352 (by decide) (by decide) h
  have h := raw_advance Raw112.raw509864 (by decide) (by decide) h
  have h := raw_advance Raw112.raw510376 (by decide) (by decide) h
  have h := raw_advance Raw112.raw510888 (by decide) (by decide) h
  have h := raw_advance Raw112.raw511400 (by decide) (by decide) h
  have h := raw_advance Raw112.raw511912 (by decide) (by decide) h
  have h := raw_advance Raw112.raw512424 (by decide) (by decide) h
  have h := raw_advance Raw112.raw512936 (by decide) (by decide) h
  have h := raw_advance Raw112.raw513448 (by decide) (by decide) h
  have h := raw_advance Raw112.raw513960 (by decide) (by decide) h
  have h := raw_advance Raw112.raw514472 (by decide) (by decide) h
  have h := raw_advance Raw112.raw514984 (by decide) (by decide) h
  have h := raw_advance Raw112.raw515496 (by decide) (by decide) h
  have h := raw_advance Raw112.raw516008 (by decide) (by decide) h
  have h := raw_advance Raw112.raw516520 (by decide) (by decide) h
  have h := raw_advance Raw112.raw517032 (by decide) (by decide) h
  have h := raw_advance Raw112.raw517544 (by decide) (by decide) h
  have h := raw_advance Raw112.raw518056 (by decide) (by decide) h
  have h := raw_advance Raw112.raw518568 (by decide) (by decide) h
  exact h
theorem partial519080 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 519080) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger519080 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
