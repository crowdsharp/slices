import Pass112.Band404392
import Pass112.Transport
import Pass112.Data420776
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger437160 : FineValid 437160 ⟨43222876891130366,43222877427107468,12988054492556899210,12988054578274240356,561440948034545674305153985519990624,true⟩ := by
  have h := ledger420776
  have h := raw_advance Raw112.raw420776 (by decide) (by decide) h
  have h := raw_advance Raw112.raw421288 (by decide) (by decide) h
  have h := raw_advance Raw112.raw421800 (by decide) (by decide) h
  have h := raw_advance Raw112.raw422312 (by decide) (by decide) h
  have h := raw_advance Raw112.raw422824 (by decide) (by decide) h
  have h := raw_advance Raw112.raw423336 (by decide) (by decide) h
  have h := raw_advance Raw112.raw423848 (by decide) (by decide) h
  have h := raw_advance Raw112.raw424360 (by decide) (by decide) h
  have h := raw_advance Raw112.raw424872 (by decide) (by decide) h
  have h := raw_advance Raw112.raw425384 (by decide) (by decide) h
  have h := raw_advance Raw112.raw425896 (by decide) (by decide) h
  have h := raw_advance Raw112.raw426408 (by decide) (by decide) h
  have h := raw_advance Raw112.raw426920 (by decide) (by decide) h
  have h := raw_advance Raw112.raw427432 (by decide) (by decide) h
  have h := raw_advance Raw112.raw427944 (by decide) (by decide) h
  have h := raw_advance Raw112.raw428456 (by decide) (by decide) h
  have h := raw_advance Raw112.raw428968 (by decide) (by decide) h
  have h := raw_advance Raw112.raw429480 (by decide) (by decide) h
  have h := raw_advance Raw112.raw429992 (by decide) (by decide) h
  have h := raw_advance Raw112.raw430504 (by decide) (by decide) h
  have h := raw_advance Raw112.raw431016 (by decide) (by decide) h
  have h := raw_advance Raw112.raw431528 (by decide) (by decide) h
  have h := raw_advance Raw112.raw432040 (by decide) (by decide) h
  have h := raw_advance Raw112.raw432552 (by decide) (by decide) h
  have h := raw_advance Raw112.raw433064 (by decide) (by decide) h
  have h := raw_advance Raw112.raw433576 (by decide) (by decide) h
  have h := raw_advance Raw112.raw434088 (by decide) (by decide) h
  have h := raw_advance Raw112.raw434600 (by decide) (by decide) h
  have h := raw_advance Raw112.raw435112 (by decide) (by decide) h
  have h := raw_advance Raw112.raw435624 (by decide) (by decide) h
  have h := raw_advance Raw112.raw436136 (by decide) (by decide) h
  have h := raw_advance Raw112.raw436648 (by decide) (by decide) h
  exact h
theorem partial437160 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 437160) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger437160 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
