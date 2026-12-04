import Pass112.Band781224
import Pass112.Transport
import Pass112.Data797608
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger813992 : FineValid 813992 ⟨41251268018021539,41251268529577639,13609705769688311068,13609705855413476012,561441442751452469519248949919401640,true⟩ := by
  have h := ledger797608
  have h := raw_advance Raw112.raw797608 (by decide) (by decide) h
  have h := raw_advance Raw112.raw798120 (by decide) (by decide) h
  have h := raw_advance Raw112.raw798632 (by decide) (by decide) h
  have h := raw_advance Raw112.raw799144 (by decide) (by decide) h
  have h := raw_advance Raw112.raw799656 (by decide) (by decide) h
  have h := raw_advance Raw112.raw800168 (by decide) (by decide) h
  have h := raw_advance Raw112.raw800680 (by decide) (by decide) h
  have h := raw_advance Raw112.raw801192 (by decide) (by decide) h
  have h := raw_advance Raw112.raw801704 (by decide) (by decide) h
  have h := raw_advance Raw112.raw802216 (by decide) (by decide) h
  have h := raw_advance Raw112.raw802728 (by decide) (by decide) h
  have h := raw_advance Raw112.raw803240 (by decide) (by decide) h
  have h := raw_advance Raw112.raw803752 (by decide) (by decide) h
  have h := raw_advance Raw112.raw804264 (by decide) (by decide) h
  have h := raw_advance Raw112.raw804776 (by decide) (by decide) h
  have h := raw_advance Raw112.raw805288 (by decide) (by decide) h
  have h := raw_advance Raw112.raw805800 (by decide) (by decide) h
  have h := raw_advance Raw112.raw806312 (by decide) (by decide) h
  have h := raw_advance Raw112.raw806824 (by decide) (by decide) h
  have h := raw_advance Raw112.raw807336 (by decide) (by decide) h
  have h := raw_advance Raw112.raw807848 (by decide) (by decide) h
  have h := raw_advance Raw112.raw808360 (by decide) (by decide) h
  have h := raw_advance Raw112.raw808872 (by decide) (by decide) h
  have h := raw_advance Raw112.raw809384 (by decide) (by decide) h
  have h := raw_advance Raw112.raw809896 (by decide) (by decide) h
  have h := raw_advance Raw112.raw810408 (by decide) (by decide) h
  have h := raw_advance Raw112.raw810920 (by decide) (by decide) h
  have h := raw_advance Raw112.raw811432 (by decide) (by decide) h
  have h := raw_advance Raw112.raw811944 (by decide) (by decide) h
  have h := raw_advance Raw112.raw812456 (by decide) (by decide) h
  have h := raw_advance Raw112.raw812968 (by decide) (by decide) h
  have h := raw_advance Raw112.raw813480 (by decide) (by decide) h
  exact h
theorem partial813992 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 813992) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger813992 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
