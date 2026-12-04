import Pass112.Band420776
import Pass112.Transport
import Pass112.Data437160
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger453544 : FineValid 453544 ⟨43102864689315675,43102865223805850,13024847519749987216,13024847605468087258,561440948034545674305153985519990624,true⟩ := by
  have h := ledger437160
  have h := raw_advance Raw112.raw437160 (by decide) (by decide) h
  have h := raw_advance Raw112.raw437672 (by decide) (by decide) h
  have h := raw_advance Raw112.raw438184 (by decide) (by decide) h
  have h := raw_advance Raw112.raw438696 (by decide) (by decide) h
  have h := raw_advance Raw112.raw439208 (by decide) (by decide) h
  have h := raw_advance Raw112.raw439720 (by decide) (by decide) h
  have h := raw_advance Raw112.raw440232 (by decide) (by decide) h
  have h := raw_advance Raw112.raw440744 (by decide) (by decide) h
  have h := raw_advance Raw112.raw441256 (by decide) (by decide) h
  have h := raw_advance Raw112.raw441768 (by decide) (by decide) h
  have h := raw_advance Raw112.raw442280 (by decide) (by decide) h
  have h := raw_advance Raw112.raw442792 (by decide) (by decide) h
  have h := raw_advance Raw112.raw443304 (by decide) (by decide) h
  have h := raw_advance Raw112.raw443816 (by decide) (by decide) h
  have h := raw_advance Raw112.raw444328 (by decide) (by decide) h
  have h := raw_advance Raw112.raw444840 (by decide) (by decide) h
  have h := raw_advance Raw112.raw445352 (by decide) (by decide) h
  have h := raw_advance Raw112.raw445864 (by decide) (by decide) h
  have h := raw_advance Raw112.raw446376 (by decide) (by decide) h
  have h := raw_advance Raw112.raw446888 (by decide) (by decide) h
  have h := raw_advance Raw112.raw447400 (by decide) (by decide) h
  have h := raw_advance Raw112.raw447912 (by decide) (by decide) h
  have h := raw_advance Raw112.raw448424 (by decide) (by decide) h
  have h := raw_advance Raw112.raw448936 (by decide) (by decide) h
  have h := raw_advance Raw112.raw449448 (by decide) (by decide) h
  have h := raw_advance Raw112.raw449960 (by decide) (by decide) h
  have h := raw_advance Raw112.raw450472 (by decide) (by decide) h
  have h := raw_advance Raw112.raw450984 (by decide) (by decide) h
  have h := raw_advance Raw112.raw451496 (by decide) (by decide) h
  have h := raw_advance Raw112.raw452008 (by decide) (by decide) h
  have h := raw_advance Raw112.raw452520 (by decide) (by decide) h
  have h := raw_advance Raw112.raw453032 (by decide) (by decide) h
  exact h
theorem partial453544 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 453544) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger453544 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
