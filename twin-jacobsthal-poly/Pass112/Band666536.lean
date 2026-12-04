import Pass112.Band650152
import Pass112.Transport
import Pass112.Data666536
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger682920 : FineValid 682920 ⟨41790596395532469,41790596913766974,13434132954147733270,13434133039871497246,561441442751452469519248949919401640,true⟩ := by
  have h := ledger666536
  have h := raw_advance Raw112.raw666536 (by decide) (by decide) h
  have h := raw_advance Raw112.raw667048 (by decide) (by decide) h
  have h := raw_advance Raw112.raw667560 (by decide) (by decide) h
  have h := raw_advance Raw112.raw668072 (by decide) (by decide) h
  have h := raw_advance Raw112.raw668584 (by decide) (by decide) h
  have h := raw_advance Raw112.raw669096 (by decide) (by decide) h
  have h := raw_advance Raw112.raw669608 (by decide) (by decide) h
  have h := raw_advance Raw112.raw670120 (by decide) (by decide) h
  have h := raw_advance Raw112.raw670632 (by decide) (by decide) h
  have h := raw_advance Raw112.raw671144 (by decide) (by decide) h
  have h := raw_advance Raw112.raw671656 (by decide) (by decide) h
  have h := raw_advance Raw112.raw672168 (by decide) (by decide) h
  have h := raw_advance Raw112.raw672680 (by decide) (by decide) h
  have h := raw_advance Raw112.raw673192 (by decide) (by decide) h
  have h := raw_advance Raw112.raw673704 (by decide) (by decide) h
  have h := raw_advance Raw112.raw674216 (by decide) (by decide) h
  have h := raw_advance Raw112.raw674728 (by decide) (by decide) h
  have h := raw_advance Raw112.raw675240 (by decide) (by decide) h
  have h := raw_advance Raw112.raw675752 (by decide) (by decide) h
  have h := raw_advance Raw112.raw676264 (by decide) (by decide) h
  have h := raw_advance Raw112.raw676776 (by decide) (by decide) h
  have h := raw_advance Raw112.raw677288 (by decide) (by decide) h
  have h := raw_advance Raw112.raw677800 (by decide) (by decide) h
  have h := raw_advance Raw112.raw678312 (by decide) (by decide) h
  have h := raw_advance Raw112.raw678824 (by decide) (by decide) h
  have h := raw_advance Raw112.raw679336 (by decide) (by decide) h
  have h := raw_advance Raw112.raw679848 (by decide) (by decide) h
  have h := raw_advance Raw112.raw680360 (by decide) (by decide) h
  have h := raw_advance Raw112.raw680872 (by decide) (by decide) h
  have h := raw_advance Raw112.raw681384 (by decide) (by decide) h
  have h := raw_advance Raw112.raw681896 (by decide) (by decide) h
  have h := raw_advance Raw112.raw682408 (by decide) (by decide) h
  exact h
theorem partial682920 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 682920) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger682920 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
