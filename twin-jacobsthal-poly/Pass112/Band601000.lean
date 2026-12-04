import Pass112.Band584616
import Pass112.Transport
import Pass112.Data601000
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger617384 : FineValid 617384 ⟨42103955604307065,42103956126422651,13333246428349592573,13333246514072332332,561441442751452469519248949919401640,true⟩ := by
  have h := ledger601000
  have h := raw_advance Raw112.raw601000 (by decide) (by decide) h
  have h := raw_advance Raw112.raw601512 (by decide) (by decide) h
  have h := raw_advance Raw112.raw602024 (by decide) (by decide) h
  have h := raw_advance Raw112.raw602536 (by decide) (by decide) h
  have h := raw_advance Raw112.raw603048 (by decide) (by decide) h
  have h := raw_advance Raw112.raw603560 (by decide) (by decide) h
  have h := raw_advance Raw112.raw604072 (by decide) (by decide) h
  have h := raw_advance Raw112.raw604584 (by decide) (by decide) h
  have h := raw_advance Raw112.raw605096 (by decide) (by decide) h
  have h := raw_advance Raw112.raw605608 (by decide) (by decide) h
  have h := raw_advance Raw112.raw606120 (by decide) (by decide) h
  have h := raw_advance Raw112.raw606632 (by decide) (by decide) h
  have h := raw_advance Raw112.raw607144 (by decide) (by decide) h
  have h := raw_advance Raw112.raw607656 (by decide) (by decide) h
  have h := raw_advance Raw112.raw608168 (by decide) (by decide) h
  have h := raw_advance Raw112.raw608680 (by decide) (by decide) h
  have h := raw_advance Raw112.raw609192 (by decide) (by decide) h
  have h := raw_advance Raw112.raw609704 (by decide) (by decide) h
  have h := raw_advance Raw112.raw610216 (by decide) (by decide) h
  have h := raw_advance Raw112.raw610728 (by decide) (by decide) h
  have h := raw_advance Raw112.raw611240 (by decide) (by decide) h
  have h := raw_advance Raw112.raw611752 (by decide) (by decide) h
  have h := raw_advance Raw112.raw612264 (by decide) (by decide) h
  have h := raw_advance Raw112.raw612776 (by decide) (by decide) h
  have h := raw_advance Raw112.raw613288 (by decide) (by decide) h
  have h := raw_advance Raw112.raw613800 (by decide) (by decide) h
  have h := raw_advance Raw112.raw614312 (by decide) (by decide) h
  have h := raw_advance Raw112.raw614824 (by decide) (by decide) h
  have h := raw_advance Raw112.raw615336 (by decide) (by decide) h
  have h := raw_advance Raw112.raw615848 (by decide) (by decide) h
  have h := raw_advance Raw112.raw616360 (by decide) (by decide) h
  have h := raw_advance Raw112.raw616872 (by decide) (by decide) h
  exact h
theorem partial617384 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 617384) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger617384 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
