import Pass112.Band535464
import Pass112.Transport
import Pass112.Data551848
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger568232 : FineValid 568232 ⟨42370293672435076,42370294197849722,13250285017777964476,13250285103499707928,561441442751452469519248949919401640,true⟩ := by
  have h := ledger551848
  have h := raw_advance Raw112.raw551848 (by decide) (by decide) h
  have h := raw_advance Raw112.raw552360 (by decide) (by decide) h
  have h := raw_advance Raw112.raw552872 (by decide) (by decide) h
  have h := raw_advance Raw112.raw553384 (by decide) (by decide) h
  have h := raw_advance Raw112.raw553896 (by decide) (by decide) h
  have h := raw_advance Raw112.raw554408 (by decide) (by decide) h
  have h := raw_advance Raw112.raw554920 (by decide) (by decide) h
  have h := raw_advance Raw112.raw555432 (by decide) (by decide) h
  have h := raw_advance Raw112.raw555944 (by decide) (by decide) h
  have h := raw_advance Raw112.raw556456 (by decide) (by decide) h
  have h := raw_advance Raw112.raw556968 (by decide) (by decide) h
  have h := raw_advance Raw112.raw557480 (by decide) (by decide) h
  have h := raw_advance Raw112.raw557992 (by decide) (by decide) h
  have h := raw_advance Raw112.raw558504 (by decide) (by decide) h
  have h := raw_advance Raw112.raw559016 (by decide) (by decide) h
  have h := raw_advance Raw112.raw559528 (by decide) (by decide) h
  have h := raw_advance Raw112.raw560040 (by decide) (by decide) h
  have h := raw_advance Raw112.raw560552 (by decide) (by decide) h
  have h := raw_advance Raw112.raw561064 (by decide) (by decide) h
  have h := raw_advance Raw112.raw561576 (by decide) (by decide) h
  have h := raw_advance Raw112.raw562088 (by decide) (by decide) h
  have h := raw_advance Raw112.raw562600 (by decide) (by decide) h
  have h := raw_advance Raw112.raw563112 (by decide) (by decide) h
  have h := raw_advance Raw112.raw563624 (by decide) (by decide) h
  have h := raw_advance Raw112.raw564136 (by decide) (by decide) h
  have h := raw_advance Raw112.raw564648 (by decide) (by decide) h
  have h := raw_advance Raw112.raw565160 (by decide) (by decide) h
  have h := raw_advance Raw112.raw565672 (by decide) (by decide) h
  have h := raw_advance Raw112.raw566184 (by decide) (by decide) h
  have h := raw_advance Raw112.raw566696 (by decide) (by decide) h
  have h := raw_advance Raw112.raw567208 (by decide) (by decide) h
  have h := raw_advance Raw112.raw567720 (by decide) (by decide) h
  exact h
theorem partial568232 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 568232) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger568232 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
