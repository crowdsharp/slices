import Pass112.Band568232
import Pass112.Transport
import Pass112.Data584616
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger601000 : FineValid 601000 ⟨42190433968945108,42190434492131835,13306350166280677313,13306350252003110657,561441442751452469519248949919401640,true⟩ := by
  have h := ledger584616
  have h := raw_advance Raw112.raw584616 (by decide) (by decide) h
  have h := raw_advance Raw112.raw585128 (by decide) (by decide) h
  have h := raw_advance Raw112.raw585640 (by decide) (by decide) h
  have h := raw_advance Raw112.raw586152 (by decide) (by decide) h
  have h := raw_advance Raw112.raw586664 (by decide) (by decide) h
  have h := raw_advance Raw112.raw587176 (by decide) (by decide) h
  have h := raw_advance Raw112.raw587688 (by decide) (by decide) h
  have h := raw_advance Raw112.raw588200 (by decide) (by decide) h
  have h := raw_advance Raw112.raw588712 (by decide) (by decide) h
  have h := raw_advance Raw112.raw589224 (by decide) (by decide) h
  have h := raw_advance Raw112.raw589736 (by decide) (by decide) h
  have h := raw_advance Raw112.raw590248 (by decide) (by decide) h
  have h := raw_advance Raw112.raw590760 (by decide) (by decide) h
  have h := raw_advance Raw112.raw591272 (by decide) (by decide) h
  have h := raw_advance Raw112.raw591784 (by decide) (by decide) h
  have h := raw_advance Raw112.raw592296 (by decide) (by decide) h
  have h := raw_advance Raw112.raw592808 (by decide) (by decide) h
  have h := raw_advance Raw112.raw593320 (by decide) (by decide) h
  have h := raw_advance Raw112.raw593832 (by decide) (by decide) h
  have h := raw_advance Raw112.raw594344 (by decide) (by decide) h
  have h := raw_advance Raw112.raw594856 (by decide) (by decide) h
  have h := raw_advance Raw112.raw595368 (by decide) (by decide) h
  have h := raw_advance Raw112.raw595880 (by decide) (by decide) h
  have h := raw_advance Raw112.raw596392 (by decide) (by decide) h
  have h := raw_advance Raw112.raw596904 (by decide) (by decide) h
  have h := raw_advance Raw112.raw597416 (by decide) (by decide) h
  have h := raw_advance Raw112.raw597928 (by decide) (by decide) h
  have h := raw_advance Raw112.raw598440 (by decide) (by decide) h
  have h := raw_advance Raw112.raw598952 (by decide) (by decide) h
  have h := raw_advance Raw112.raw599464 (by decide) (by decide) h
  have h := raw_advance Raw112.raw599976 (by decide) (by decide) h
  have h := raw_advance Raw112.raw600488 (by decide) (by decide) h
  exact h
theorem partial601000 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 601000) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger601000 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
