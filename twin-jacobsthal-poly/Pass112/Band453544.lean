import Pass112.Band437160
import Pass112.Transport
import Pass112.Data453544
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger469928 : FineValid 469928 ⟨42986705316845068,42986705849896080,13060334723227316204,13060334808946098842,561441442751452469519248949919401640,true⟩ := by
  have h := ledger453544
  have h := raw_advance Raw112.raw453544 (by decide) (by decide) h
  have h := raw_advance Raw112.raw454056 (by decide) (by decide) h
  have h := raw_advance Raw112.raw454568 (by decide) (by decide) h
  have h := raw_advance Raw112.raw455080 (by decide) (by decide) h
  have h := raw_advance Raw112.raw455592 (by decide) (by decide) h
  have h := raw_advance Raw112.raw456104 (by decide) (by decide) h
  have h := raw_advance Raw112.raw456616 (by decide) (by decide) h
  have h := raw_advance Raw112.raw457128 (by decide) (by decide) h
  have h := raw_advance Raw112.raw457640 (by decide) (by decide) h
  have h := raw_advance Raw112.raw458152 (by decide) (by decide) h
  have h := raw_advance Raw112.raw458664 (by decide) (by decide) h
  have h := raw_advance Raw112.raw459176 (by decide) (by decide) h
  have h := raw_advance Raw112.raw459688 (by decide) (by decide) h
  have h := raw_advance Raw112.raw460200 (by decide) (by decide) h
  have h := raw_advance Raw112.raw460712 (by decide) (by decide) h
  have h := raw_advance Raw112.raw461224 (by decide) (by decide) h
  have h := raw_advance Raw112.raw461736 (by decide) (by decide) h
  have h := raw_advance Raw112.raw462248 (by decide) (by decide) h
  have h := raw_advance Raw112.raw462760 (by decide) (by decide) h
  have h := raw_advance Raw112.raw463272 (by decide) (by decide) h
  have h := raw_advance Raw112.raw463784 (by decide) (by decide) h
  have h := raw_advance Raw112.raw464296 (by decide) (by decide) h
  have h := raw_advance Raw112.raw464808 (by decide) (by decide) h
  have h := raw_advance Raw112.raw465320 (by decide) (by decide) h
  have h := raw_advance Raw112.raw465832 (by decide) (by decide) h
  have h := raw_advance Raw112.raw466344 (by decide) (by decide) h
  have h := raw_advance Raw112.raw466856 (by decide) (by decide) h
  have h := raw_advance Raw112.raw467368 (by decide) (by decide) h
  have h := raw_advance Raw112.raw467880 (by decide) (by decide) h
  have h := raw_advance Raw112.raw468392 (by decide) (by decide) h
  have h := raw_advance Raw112.raw468904 (by decide) (by decide) h
  have h := raw_advance Raw112.raw469416 (by decide) (by decide) h
  exact h
theorem partial469928 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 469928) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger469928 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
