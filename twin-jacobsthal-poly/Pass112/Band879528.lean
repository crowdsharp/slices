import Pass112.Band863144
import Pass112.Transport
import Pass112.Data879528
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger895912 : FineValid 895912 ⟨40961593359788706,40961593867758556,13705597425609423056,13705597511335196804,561441442751452469519248949919401640,true⟩ := by
  have h := ledger879528
  have h := raw_advance Raw112.raw879528 (by decide) (by decide) h
  have h := raw_advance Raw112.raw880040 (by decide) (by decide) h
  have h := raw_advance Raw112.raw880552 (by decide) (by decide) h
  have h := raw_advance Raw112.raw881064 (by decide) (by decide) h
  have h := raw_advance Raw112.raw881576 (by decide) (by decide) h
  have h := raw_advance Raw112.raw882088 (by decide) (by decide) h
  have h := raw_advance Raw112.raw882600 (by decide) (by decide) h
  have h := raw_advance Raw112.raw883112 (by decide) (by decide) h
  have h := raw_advance Raw112.raw883624 (by decide) (by decide) h
  have h := raw_advance Raw112.raw884136 (by decide) (by decide) h
  have h := raw_advance Raw112.raw884648 (by decide) (by decide) h
  have h := raw_advance Raw112.raw885160 (by decide) (by decide) h
  have h := raw_advance Raw112.raw885672 (by decide) (by decide) h
  have h := raw_advance Raw112.raw886184 (by decide) (by decide) h
  have h := raw_advance Raw112.raw886696 (by decide) (by decide) h
  have h := raw_advance Raw112.raw887208 (by decide) (by decide) h
  have h := raw_advance Raw112.raw887720 (by decide) (by decide) h
  have h := raw_advance Raw112.raw888232 (by decide) (by decide) h
  have h := raw_advance Raw112.raw888744 (by decide) (by decide) h
  have h := raw_advance Raw112.raw889256 (by decide) (by decide) h
  have h := raw_advance Raw112.raw889768 (by decide) (by decide) h
  have h := raw_advance Raw112.raw890280 (by decide) (by decide) h
  have h := raw_advance Raw112.raw890792 (by decide) (by decide) h
  have h := raw_advance Raw112.raw891304 (by decide) (by decide) h
  have h := raw_advance Raw112.raw891816 (by decide) (by decide) h
  have h := raw_advance Raw112.raw892328 (by decide) (by decide) h
  have h := raw_advance Raw112.raw892840 (by decide) (by decide) h
  have h := raw_advance Raw112.raw893352 (by decide) (by decide) h
  have h := raw_advance Raw112.raw893864 (by decide) (by decide) h
  have h := raw_advance Raw112.raw894376 (by decide) (by decide) h
  have h := raw_advance Raw112.raw894888 (by decide) (by decide) h
  have h := raw_advance Raw112.raw895400 (by decide) (by decide) h
  exact h
theorem partial895912 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 895912) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger895912 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
