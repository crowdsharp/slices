import Pass112.Band338856
import Pass112.Transport
import Pass112.Data355240
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger371624 : FineValid 371624 ⟨43771822030900127,43771822573679103,12825637822180815201,12825637907894074298,561440948034545674305153985519990624,true⟩ := by
  have h := ledger355240
  have h := raw_advance Raw112.raw355240 (by decide) (by decide) h
  have h := raw_advance Raw112.raw355752 (by decide) (by decide) h
  have h := raw_advance Raw112.raw356264 (by decide) (by decide) h
  have h := raw_advance Raw112.raw356776 (by decide) (by decide) h
  have h := raw_advance Raw112.raw357288 (by decide) (by decide) h
  have h := raw_advance Raw112.raw357800 (by decide) (by decide) h
  have h := raw_advance Raw112.raw358312 (by decide) (by decide) h
  have h := raw_advance Raw112.raw358824 (by decide) (by decide) h
  have h := raw_advance Raw112.raw359336 (by decide) (by decide) h
  have h := raw_advance Raw112.raw359848 (by decide) (by decide) h
  have h := raw_advance Raw112.raw360360 (by decide) (by decide) h
  have h := raw_advance Raw112.raw360872 (by decide) (by decide) h
  have h := raw_advance Raw112.raw361384 (by decide) (by decide) h
  have h := raw_advance Raw112.raw361896 (by decide) (by decide) h
  have h := raw_advance Raw112.raw362408 (by decide) (by decide) h
  have h := raw_advance Raw112.raw362920 (by decide) (by decide) h
  have h := raw_advance Raw112.raw363432 (by decide) (by decide) h
  have h := raw_advance Raw112.raw363944 (by decide) (by decide) h
  have h := raw_advance Raw112.raw364456 (by decide) (by decide) h
  have h := raw_advance Raw112.raw364968 (by decide) (by decide) h
  have h := raw_advance Raw112.raw365480 (by decide) (by decide) h
  have h := raw_advance Raw112.raw365992 (by decide) (by decide) h
  have h := raw_advance Raw112.raw366504 (by decide) (by decide) h
  have h := raw_advance Raw112.raw367016 (by decide) (by decide) h
  have h := raw_advance Raw112.raw367528 (by decide) (by decide) h
  have h := raw_advance Raw112.raw368040 (by decide) (by decide) h
  have h := raw_advance Raw112.raw368552 (by decide) (by decide) h
  have h := raw_advance Raw112.raw369064 (by decide) (by decide) h
  have h := raw_advance Raw112.raw369576 (by decide) (by decide) h
  have h := raw_advance Raw112.raw370088 (by decide) (by decide) h
  have h := raw_advance Raw112.raw370600 (by decide) (by decide) h
  have h := raw_advance Raw112.raw371112 (by decide) (by decide) h
  exact h
theorem partial371624 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 371624) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger371624 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
