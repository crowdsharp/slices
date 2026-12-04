import Pass112.Band306088
import Pass112.Transport
import Pass112.Data322472
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger338856 : FineValid 338856 ⟨44085605345009759,44085605891677147,12733330470127865078,12733330555838155139,561440948034545674305153985519990624,true⟩ := by
  have h := ledger322472
  have h := raw_advance Raw112.raw322472 (by decide) (by decide) h
  have h := raw_advance Raw112.raw322984 (by decide) (by decide) h
  have h := raw_advance Raw112.raw323496 (by decide) (by decide) h
  have h := raw_advance Raw112.raw324008 (by decide) (by decide) h
  have h := raw_advance Raw112.raw324520 (by decide) (by decide) h
  have h := raw_advance Raw112.raw325032 (by decide) (by decide) h
  have h := raw_advance Raw112.raw325544 (by decide) (by decide) h
  have h := raw_advance Raw112.raw326056 (by decide) (by decide) h
  have h := raw_advance Raw112.raw326568 (by decide) (by decide) h
  have h := raw_advance Raw112.raw327080 (by decide) (by decide) h
  have h := raw_advance Raw112.raw327592 (by decide) (by decide) h
  have h := raw_advance Raw112.raw328104 (by decide) (by decide) h
  have h := raw_advance Raw112.raw328616 (by decide) (by decide) h
  have h := raw_advance Raw112.raw329128 (by decide) (by decide) h
  have h := raw_advance Raw112.raw329640 (by decide) (by decide) h
  have h := raw_advance Raw112.raw330152 (by decide) (by decide) h
  have h := raw_advance Raw112.raw330664 (by decide) (by decide) h
  have h := raw_advance Raw112.raw331176 (by decide) (by decide) h
  have h := raw_advance Raw112.raw331688 (by decide) (by decide) h
  have h := raw_advance Raw112.raw332200 (by decide) (by decide) h
  have h := raw_advance Raw112.raw332712 (by decide) (by decide) h
  have h := raw_advance Raw112.raw333224 (by decide) (by decide) h
  have h := raw_advance Raw112.raw333736 (by decide) (by decide) h
  have h := raw_advance Raw112.raw334248 (by decide) (by decide) h
  have h := raw_advance Raw112.raw334760 (by decide) (by decide) h
  have h := raw_advance Raw112.raw335272 (by decide) (by decide) h
  have h := raw_advance Raw112.raw335784 (by decide) (by decide) h
  have h := raw_advance Raw112.raw336296 (by decide) (by decide) h
  have h := raw_advance Raw112.raw336808 (by decide) (by decide) h
  have h := raw_advance Raw112.raw337320 (by decide) (by decide) h
  have h := raw_advance Raw112.raw337832 (by decide) (by decide) h
  have h := raw_advance Raw112.raw338344 (by decide) (by decide) h
  exact h
theorem partial338856 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 338856) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger338856 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
