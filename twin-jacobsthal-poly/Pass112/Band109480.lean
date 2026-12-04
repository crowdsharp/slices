import Pass111.Verified
import Pass112.Transport
import Pass112.Data109480
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger125864 : FineValid 125864 ⟨47801535185667278,47801535778394484,11742957190754245220,11742957276355490527,561396829404829046829966696255431424,true⟩ := by
  have h := fineBand100000 fine_initial
  have h := raw_advance Raw112.raw109480 (by decide) (by decide) h
  have h := raw_advance Raw112.raw109992 (by decide) (by decide) h
  have h := raw_advance Raw112.raw110504 (by decide) (by decide) h
  have h := raw_advance Raw112.raw111016 (by decide) (by decide) h
  have h := raw_advance Raw112.raw111528 (by decide) (by decide) h
  have h := raw_advance Raw112.raw112040 (by decide) (by decide) h
  have h := raw_advance Raw112.raw112552 (by decide) (by decide) h
  have h := raw_advance Raw112.raw113064 (by decide) (by decide) h
  have h := raw_advance Raw112.raw113576 (by decide) (by decide) h
  have h := raw_advance Raw112.raw114088 (by decide) (by decide) h
  have h := raw_advance Raw112.raw114600 (by decide) (by decide) h
  have h := raw_advance Raw112.raw115112 (by decide) (by decide) h
  have h := raw_advance Raw112.raw115624 (by decide) (by decide) h
  have h := raw_advance Raw112.raw116136 (by decide) (by decide) h
  have h := raw_advance Raw112.raw116648 (by decide) (by decide) h
  have h := raw_advance Raw112.raw117160 (by decide) (by decide) h
  have h := raw_advance Raw112.raw117672 (by decide) (by decide) h
  have h := raw_advance Raw112.raw118184 (by decide) (by decide) h
  have h := raw_advance Raw112.raw118696 (by decide) (by decide) h
  have h := raw_advance Raw112.raw119208 (by decide) (by decide) h
  have h := raw_advance Raw112.raw119720 (by decide) (by decide) h
  have h := raw_advance Raw112.raw120232 (by decide) (by decide) h
  have h := raw_advance Raw112.raw120744 (by decide) (by decide) h
  have h := raw_advance Raw112.raw121256 (by decide) (by decide) h
  have h := raw_advance Raw112.raw121768 (by decide) (by decide) h
  have h := raw_advance Raw112.raw122280 (by decide) (by decide) h
  have h := raw_advance Raw112.raw122792 (by decide) (by decide) h
  have h := raw_advance Raw112.raw123304 (by decide) (by decide) h
  have h := raw_advance Raw112.raw123816 (by decide) (by decide) h
  have h := raw_advance Raw112.raw124328 (by decide) (by decide) h
  have h := raw_advance Raw112.raw124840 (by decide) (by decide) h
  have h := raw_advance Raw112.raw125352 (by decide) (by decide) h
  exact h
theorem partial125864 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 125864) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger125864 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
