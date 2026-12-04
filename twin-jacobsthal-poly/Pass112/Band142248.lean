import Pass112.Band125864
import Pass112.Transport
import Pass112.Data142248
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger158632 : FineValid 158632 ⟨46877279439560604,46877280020830031,11974342286085327808,11974342371733376946,561396829404829046829966696255431424,true⟩ := by
  have h := ledger142248
  have h := raw_advance Raw112.raw142248 (by decide) (by decide) h
  have h := raw_advance Raw112.raw142760 (by decide) (by decide) h
  have h := raw_advance Raw112.raw143272 (by decide) (by decide) h
  have h := raw_advance Raw112.raw143784 (by decide) (by decide) h
  have h := raw_advance Raw112.raw144296 (by decide) (by decide) h
  have h := raw_advance Raw112.raw144808 (by decide) (by decide) h
  have h := raw_advance Raw112.raw145320 (by decide) (by decide) h
  have h := raw_advance Raw112.raw145832 (by decide) (by decide) h
  have h := raw_advance Raw112.raw146344 (by decide) (by decide) h
  have h := raw_advance Raw112.raw146856 (by decide) (by decide) h
  have h := raw_advance Raw112.raw147368 (by decide) (by decide) h
  have h := raw_advance Raw112.raw147880 (by decide) (by decide) h
  have h := raw_advance Raw112.raw148392 (by decide) (by decide) h
  have h := raw_advance Raw112.raw148904 (by decide) (by decide) h
  have h := raw_advance Raw112.raw149416 (by decide) (by decide) h
  have h := raw_advance Raw112.raw149928 (by decide) (by decide) h
  have h := raw_advance Raw112.raw150440 (by decide) (by decide) h
  have h := raw_advance Raw112.raw150952 (by decide) (by decide) h
  have h := raw_advance Raw112.raw151464 (by decide) (by decide) h
  have h := raw_advance Raw112.raw151976 (by decide) (by decide) h
  have h := raw_advance Raw112.raw152488 (by decide) (by decide) h
  have h := raw_advance Raw112.raw153000 (by decide) (by decide) h
  have h := raw_advance Raw112.raw153512 (by decide) (by decide) h
  have h := raw_advance Raw112.raw154024 (by decide) (by decide) h
  have h := raw_advance Raw112.raw154536 (by decide) (by decide) h
  have h := raw_advance Raw112.raw155048 (by decide) (by decide) h
  have h := raw_advance Raw112.raw155560 (by decide) (by decide) h
  have h := raw_advance Raw112.raw156072 (by decide) (by decide) h
  have h := raw_advance Raw112.raw156584 (by decide) (by decide) h
  have h := raw_advance Raw112.raw157096 (by decide) (by decide) h
  have h := raw_advance Raw112.raw157608 (by decide) (by decide) h
  have h := raw_advance Raw112.raw158120 (by decide) (by decide) h
  exact h
theorem partial158632 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 158632) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger158632 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
