import Pass112.Band732072
import Pass112.Transport
import Pass112.Data748456
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger764840 : FineValid 764840 ⟨41441645983972812,41441646497886167,13547421893368910886,13547421979093626248,561441442751452469519248949919401640,true⟩ := by
  have h := ledger748456
  have h := raw_advance Raw112.raw748456 (by decide) (by decide) h
  have h := raw_advance Raw112.raw748968 (by decide) (by decide) h
  have h := raw_advance Raw112.raw749480 (by decide) (by decide) h
  have h := raw_advance Raw112.raw749992 (by decide) (by decide) h
  have h := raw_advance Raw112.raw750504 (by decide) (by decide) h
  have h := raw_advance Raw112.raw751016 (by decide) (by decide) h
  have h := raw_advance Raw112.raw751528 (by decide) (by decide) h
  have h := raw_advance Raw112.raw752040 (by decide) (by decide) h
  have h := raw_advance Raw112.raw752552 (by decide) (by decide) h
  have h := raw_advance Raw112.raw753064 (by decide) (by decide) h
  have h := raw_advance Raw112.raw753576 (by decide) (by decide) h
  have h := raw_advance Raw112.raw754088 (by decide) (by decide) h
  have h := raw_advance Raw112.raw754600 (by decide) (by decide) h
  have h := raw_advance Raw112.raw755112 (by decide) (by decide) h
  have h := raw_advance Raw112.raw755624 (by decide) (by decide) h
  have h := raw_advance Raw112.raw756136 (by decide) (by decide) h
  have h := raw_advance Raw112.raw756648 (by decide) (by decide) h
  have h := raw_advance Raw112.raw757160 (by decide) (by decide) h
  have h := raw_advance Raw112.raw757672 (by decide) (by decide) h
  have h := raw_advance Raw112.raw758184 (by decide) (by decide) h
  have h := raw_advance Raw112.raw758696 (by decide) (by decide) h
  have h := raw_advance Raw112.raw759208 (by decide) (by decide) h
  have h := raw_advance Raw112.raw759720 (by decide) (by decide) h
  have h := raw_advance Raw112.raw760232 (by decide) (by decide) h
  have h := raw_advance Raw112.raw760744 (by decide) (by decide) h
  have h := raw_advance Raw112.raw761256 (by decide) (by decide) h
  have h := raw_advance Raw112.raw761768 (by decide) (by decide) h
  have h := raw_advance Raw112.raw762280 (by decide) (by decide) h
  have h := raw_advance Raw112.raw762792 (by decide) (by decide) h
  have h := raw_advance Raw112.raw763304 (by decide) (by decide) h
  have h := raw_advance Raw112.raw763816 (by decide) (by decide) h
  have h := raw_advance Raw112.raw764328 (by decide) (by decide) h
  exact h
theorem partial764840 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 764840) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger764840 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
