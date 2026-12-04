import Pass112.Band224168
import Pass112.Transport
import Pass112.Data240552
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger256936 : FineValid 256936 ⟨45066356644020596,45066357202842794,12456582258405518889,12456582344102849332,561423567226492522518691587880723930,true⟩ := by
  have h := ledger240552
  have h := raw_advance Raw112.raw240552 (by decide) (by decide) h
  have h := raw_advance Raw112.raw241064 (by decide) (by decide) h
  have h := raw_advance Raw112.raw241576 (by decide) (by decide) h
  have h := raw_advance Raw112.raw242088 (by decide) (by decide) h
  have h := raw_advance Raw112.raw242600 (by decide) (by decide) h
  have h := raw_advance Raw112.raw243112 (by decide) (by decide) h
  have h := raw_advance Raw112.raw243624 (by decide) (by decide) h
  have h := raw_advance Raw112.raw244136 (by decide) (by decide) h
  have h := raw_advance Raw112.raw244648 (by decide) (by decide) h
  have h := raw_advance Raw112.raw245160 (by decide) (by decide) h
  have h := raw_advance Raw112.raw245672 (by decide) (by decide) h
  have h := raw_advance Raw112.raw246184 (by decide) (by decide) h
  have h := raw_advance Raw112.raw246696 (by decide) (by decide) h
  have h := raw_advance Raw112.raw247208 (by decide) (by decide) h
  have h := raw_advance Raw112.raw247720 (by decide) (by decide) h
  have h := raw_advance Raw112.raw248232 (by decide) (by decide) h
  have h := raw_advance Raw112.raw248744 (by decide) (by decide) h
  have h := raw_advance Raw112.raw249256 (by decide) (by decide) h
  have h := raw_advance Raw112.raw249768 (by decide) (by decide) h
  have h := raw_advance Raw112.raw250280 (by decide) (by decide) h
  have h := raw_advance Raw112.raw250792 (by decide) (by decide) h
  have h := raw_advance Raw112.raw251304 (by decide) (by decide) h
  have h := raw_advance Raw112.raw251816 (by decide) (by decide) h
  have h := raw_advance Raw112.raw252328 (by decide) (by decide) h
  have h := raw_advance Raw112.raw252840 (by decide) (by decide) h
  have h := raw_advance Raw112.raw253352 (by decide) (by decide) h
  have h := raw_advance Raw112.raw253864 (by decide) (by decide) h
  have h := raw_advance Raw112.raw254376 (by decide) (by decide) h
  have h := raw_advance Raw112.raw254888 (by decide) (by decide) h
  have h := raw_advance Raw112.raw255400 (by decide) (by decide) h
  have h := raw_advance Raw112.raw255912 (by decide) (by decide) h
  have h := raw_advance Raw112.raw256424 (by decide) (by decide) h
  exact h
theorem partial256936 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 256936) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger256936 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
