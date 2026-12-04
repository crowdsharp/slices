import Pass112.Band273320
import Pass112.Transport
import Pass112.Data289704
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger306088 : FineValid 306088 ⟨44444300663882369,44444301214994976,12631627874062876227,12631627959769204521,561440948034545674305153985519990624,true⟩ := by
  have h := ledger289704
  have h := raw_advance Raw112.raw289704 (by decide) (by decide) h
  have h := raw_advance Raw112.raw290216 (by decide) (by decide) h
  have h := raw_advance Raw112.raw290728 (by decide) (by decide) h
  have h := raw_advance Raw112.raw291240 (by decide) (by decide) h
  have h := raw_advance Raw112.raw291752 (by decide) (by decide) h
  have h := raw_advance Raw112.raw292264 (by decide) (by decide) h
  have h := raw_advance Raw112.raw292776 (by decide) (by decide) h
  have h := raw_advance Raw112.raw293288 (by decide) (by decide) h
  have h := raw_advance Raw112.raw293800 (by decide) (by decide) h
  have h := raw_advance Raw112.raw294312 (by decide) (by decide) h
  have h := raw_advance Raw112.raw294824 (by decide) (by decide) h
  have h := raw_advance Raw112.raw295336 (by decide) (by decide) h
  have h := raw_advance Raw112.raw295848 (by decide) (by decide) h
  have h := raw_advance Raw112.raw296360 (by decide) (by decide) h
  have h := raw_advance Raw112.raw296872 (by decide) (by decide) h
  have h := raw_advance Raw112.raw297384 (by decide) (by decide) h
  have h := raw_advance Raw112.raw297896 (by decide) (by decide) h
  have h := raw_advance Raw112.raw298408 (by decide) (by decide) h
  have h := raw_advance Raw112.raw298920 (by decide) (by decide) h
  have h := raw_advance Raw112.raw299432 (by decide) (by decide) h
  have h := raw_advance Raw112.raw299944 (by decide) (by decide) h
  have h := raw_advance Raw112.raw300456 (by decide) (by decide) h
  have h := raw_advance Raw112.raw300968 (by decide) (by decide) h
  have h := raw_advance Raw112.raw301480 (by decide) (by decide) h
  have h := raw_advance Raw112.raw301992 (by decide) (by decide) h
  have h := raw_advance Raw112.raw302504 (by decide) (by decide) h
  have h := raw_advance Raw112.raw303016 (by decide) (by decide) h
  have h := raw_advance Raw112.raw303528 (by decide) (by decide) h
  have h := raw_advance Raw112.raw304040 (by decide) (by decide) h
  have h := raw_advance Raw112.raw304552 (by decide) (by decide) h
  have h := raw_advance Raw112.raw305064 (by decide) (by decide) h
  have h := raw_advance Raw112.raw305576 (by decide) (by decide) h
  exact h
theorem partial306088 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 306088) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger306088 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
