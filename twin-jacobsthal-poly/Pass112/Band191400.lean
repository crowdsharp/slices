import Pass112.Band175016
import Pass112.Transport
import Pass112.Data191400
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger207784 : FineValid 207784 ⟨45847411756445831,45847412324949096,12244254310357547702,12244254396038800641,561423567226492522518691587880723930,true⟩ := by
  have h := ledger191400
  have h := raw_advance Raw112.raw191400 (by decide) (by decide) h
  have h := raw_advance Raw112.raw191912 (by decide) (by decide) h
  have h := raw_advance Raw112.raw192424 (by decide) (by decide) h
  have h := raw_advance Raw112.raw192936 (by decide) (by decide) h
  have h := raw_advance Raw112.raw193448 (by decide) (by decide) h
  have h := raw_advance Raw112.raw193960 (by decide) (by decide) h
  have h := raw_advance Raw112.raw194472 (by decide) (by decide) h
  have h := raw_advance Raw112.raw194984 (by decide) (by decide) h
  have h := raw_advance Raw112.raw195496 (by decide) (by decide) h
  have h := raw_advance Raw112.raw196008 (by decide) (by decide) h
  have h := raw_advance Raw112.raw196520 (by decide) (by decide) h
  have h := raw_advance Raw112.raw197032 (by decide) (by decide) h
  have h := raw_advance Raw112.raw197544 (by decide) (by decide) h
  have h := raw_advance Raw112.raw198056 (by decide) (by decide) h
  have h := raw_advance Raw112.raw198568 (by decide) (by decide) h
  have h := raw_advance Raw112.raw199080 (by decide) (by decide) h
  have h := raw_advance Raw112.raw199592 (by decide) (by decide) h
  have h := raw_advance Raw112.raw200104 (by decide) (by decide) h
  have h := raw_advance Raw112.raw200616 (by decide) (by decide) h
  have h := raw_advance Raw112.raw201128 (by decide) (by decide) h
  have h := raw_advance Raw112.raw201640 (by decide) (by decide) h
  have h := raw_advance Raw112.raw202152 (by decide) (by decide) h
  have h := raw_advance Raw112.raw202664 (by decide) (by decide) h
  have h := raw_advance Raw112.raw203176 (by decide) (by decide) h
  have h := raw_advance Raw112.raw203688 (by decide) (by decide) h
  have h := raw_advance Raw112.raw204200 (by decide) (by decide) h
  have h := raw_advance Raw112.raw204712 (by decide) (by decide) h
  have h := raw_advance Raw112.raw205224 (by decide) (by decide) h
  have h := raw_advance Raw112.raw205736 (by decide) (by decide) h
  have h := raw_advance Raw112.raw206248 (by decide) (by decide) h
  have h := raw_advance Raw112.raw206760 (by decide) (by decide) h
  have h := raw_advance Raw112.raw207272 (by decide) (by decide) h
  exact h
theorem partial207784 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 207784) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger207784 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
