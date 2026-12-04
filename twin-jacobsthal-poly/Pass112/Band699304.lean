import Pass112.Band682920
import Pass112.Transport
import Pass112.Data699304
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger715688 : FineValid 715688 ⟨41644593445559337,41644593961985779,13480999549546715011,13480999635270895498,561441442751452469519248949919401640,true⟩ := by
  have h := ledger699304
  have h := raw_advance Raw112.raw699304 (by decide) (by decide) h
  have h := raw_advance Raw112.raw699816 (by decide) (by decide) h
  have h := raw_advance Raw112.raw700328 (by decide) (by decide) h
  have h := raw_advance Raw112.raw700840 (by decide) (by decide) h
  have h := raw_advance Raw112.raw701352 (by decide) (by decide) h
  have h := raw_advance Raw112.raw701864 (by decide) (by decide) h
  have h := raw_advance Raw112.raw702376 (by decide) (by decide) h
  have h := raw_advance Raw112.raw702888 (by decide) (by decide) h
  have h := raw_advance Raw112.raw703400 (by decide) (by decide) h
  have h := raw_advance Raw112.raw703912 (by decide) (by decide) h
  have h := raw_advance Raw112.raw704424 (by decide) (by decide) h
  have h := raw_advance Raw112.raw704936 (by decide) (by decide) h
  have h := raw_advance Raw112.raw705448 (by decide) (by decide) h
  have h := raw_advance Raw112.raw705960 (by decide) (by decide) h
  have h := raw_advance Raw112.raw706472 (by decide) (by decide) h
  have h := raw_advance Raw112.raw706984 (by decide) (by decide) h
  have h := raw_advance Raw112.raw707496 (by decide) (by decide) h
  have h := raw_advance Raw112.raw708008 (by decide) (by decide) h
  have h := raw_advance Raw112.raw708520 (by decide) (by decide) h
  have h := raw_advance Raw112.raw709032 (by decide) (by decide) h
  have h := raw_advance Raw112.raw709544 (by decide) (by decide) h
  have h := raw_advance Raw112.raw710056 (by decide) (by decide) h
  have h := raw_advance Raw112.raw710568 (by decide) (by decide) h
  have h := raw_advance Raw112.raw711080 (by decide) (by decide) h
  have h := raw_advance Raw112.raw711592 (by decide) (by decide) h
  have h := raw_advance Raw112.raw712104 (by decide) (by decide) h
  have h := raw_advance Raw112.raw712616 (by decide) (by decide) h
  have h := raw_advance Raw112.raw713128 (by decide) (by decide) h
  have h := raw_advance Raw112.raw713640 (by decide) (by decide) h
  have h := raw_advance Raw112.raw714152 (by decide) (by decide) h
  have h := raw_advance Raw112.raw714664 (by decide) (by decide) h
  have h := raw_advance Raw112.raw715176 (by decide) (by decide) h
  exact h
theorem partial715688 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 715688) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger715688 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
