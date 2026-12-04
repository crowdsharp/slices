import Pass112.Band191400
import Pass112.Transport
import Pass112.Data207784
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger224168 : FineValid 224168 ⟨45564912315275987,45564912880277632,12320151002511230709,12320151088199024016,561423567226492522518691587880723930,true⟩ := by
  have h := ledger207784
  have h := raw_advance Raw112.raw207784 (by decide) (by decide) h
  have h := raw_advance Raw112.raw208296 (by decide) (by decide) h
  have h := raw_advance Raw112.raw208808 (by decide) (by decide) h
  have h := raw_advance Raw112.raw209320 (by decide) (by decide) h
  have h := raw_advance Raw112.raw209832 (by decide) (by decide) h
  have h := raw_advance Raw112.raw210344 (by decide) (by decide) h
  have h := raw_advance Raw112.raw210856 (by decide) (by decide) h
  have h := raw_advance Raw112.raw211368 (by decide) (by decide) h
  have h := raw_advance Raw112.raw211880 (by decide) (by decide) h
  have h := raw_advance Raw112.raw212392 (by decide) (by decide) h
  have h := raw_advance Raw112.raw212904 (by decide) (by decide) h
  have h := raw_advance Raw112.raw213416 (by decide) (by decide) h
  have h := raw_advance Raw112.raw213928 (by decide) (by decide) h
  have h := raw_advance Raw112.raw214440 (by decide) (by decide) h
  have h := raw_advance Raw112.raw214952 (by decide) (by decide) h
  have h := raw_advance Raw112.raw215464 (by decide) (by decide) h
  have h := raw_advance Raw112.raw215976 (by decide) (by decide) h
  have h := raw_advance Raw112.raw216488 (by decide) (by decide) h
  have h := raw_advance Raw112.raw217000 (by decide) (by decide) h
  have h := raw_advance Raw112.raw217512 (by decide) (by decide) h
  have h := raw_advance Raw112.raw218024 (by decide) (by decide) h
  have h := raw_advance Raw112.raw218536 (by decide) (by decide) h
  have h := raw_advance Raw112.raw219048 (by decide) (by decide) h
  have h := raw_advance Raw112.raw219560 (by decide) (by decide) h
  have h := raw_advance Raw112.raw220072 (by decide) (by decide) h
  have h := raw_advance Raw112.raw220584 (by decide) (by decide) h
  have h := raw_advance Raw112.raw221096 (by decide) (by decide) h
  have h := raw_advance Raw112.raw221608 (by decide) (by decide) h
  have h := raw_advance Raw112.raw222120 (by decide) (by decide) h
  have h := raw_advance Raw112.raw222632 (by decide) (by decide) h
  have h := raw_advance Raw112.raw223144 (by decide) (by decide) h
  have h := raw_advance Raw112.raw223656 (by decide) (by decide) h
  exact h
theorem partial224168 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 224168) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger224168 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
