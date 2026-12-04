import Pass112.Band813992
import Pass112.Transport
import Pass112.Data830376
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger846760 : FineValid 846760 ⟨41131929460010935,41131929970089505,13649172533233123325,13649172618958550154,561441442751452469519248949919401640,true⟩ := by
  have h := ledger830376
  have h := raw_advance Raw112.raw830376 (by decide) (by decide) h
  have h := raw_advance Raw112.raw830888 (by decide) (by decide) h
  have h := raw_advance Raw112.raw831400 (by decide) (by decide) h
  have h := raw_advance Raw112.raw831912 (by decide) (by decide) h
  have h := raw_advance Raw112.raw832424 (by decide) (by decide) h
  have h := raw_advance Raw112.raw832936 (by decide) (by decide) h
  have h := raw_advance Raw112.raw833448 (by decide) (by decide) h
  have h := raw_advance Raw112.raw833960 (by decide) (by decide) h
  have h := raw_advance Raw112.raw834472 (by decide) (by decide) h
  have h := raw_advance Raw112.raw834984 (by decide) (by decide) h
  have h := raw_advance Raw112.raw835496 (by decide) (by decide) h
  have h := raw_advance Raw112.raw836008 (by decide) (by decide) h
  have h := raw_advance Raw112.raw836520 (by decide) (by decide) h
  have h := raw_advance Raw112.raw837032 (by decide) (by decide) h
  have h := raw_advance Raw112.raw837544 (by decide) (by decide) h
  have h := raw_advance Raw112.raw838056 (by decide) (by decide) h
  have h := raw_advance Raw112.raw838568 (by decide) (by decide) h
  have h := raw_advance Raw112.raw839080 (by decide) (by decide) h
  have h := raw_advance Raw112.raw839592 (by decide) (by decide) h
  have h := raw_advance Raw112.raw840104 (by decide) (by decide) h
  have h := raw_advance Raw112.raw840616 (by decide) (by decide) h
  have h := raw_advance Raw112.raw841128 (by decide) (by decide) h
  have h := raw_advance Raw112.raw841640 (by decide) (by decide) h
  have h := raw_advance Raw112.raw842152 (by decide) (by decide) h
  have h := raw_advance Raw112.raw842664 (by decide) (by decide) h
  have h := raw_advance Raw112.raw843176 (by decide) (by decide) h
  have h := raw_advance Raw112.raw843688 (by decide) (by decide) h
  have h := raw_advance Raw112.raw844200 (by decide) (by decide) h
  have h := raw_advance Raw112.raw844712 (by decide) (by decide) h
  have h := raw_advance Raw112.raw845224 (by decide) (by decide) h
  have h := raw_advance Raw112.raw845736 (by decide) (by decide) h
  have h := raw_advance Raw112.raw846248 (by decide) (by decide) h
  exact h
theorem partial846760 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 846760) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger846760 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
