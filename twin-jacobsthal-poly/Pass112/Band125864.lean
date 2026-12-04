import Pass112.Band109480
import Pass112.Transport
import Pass112.Data125864
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger142248 : FineValid 142248 ⟨47304494425533613,47304495012099037,11865327244953773604,11865327330582443293,561396829404829046829966696255431424,true⟩ := by
  have h := ledger125864
  have h := raw_advance Raw112.raw125864 (by decide) (by decide) h
  have h := raw_advance Raw112.raw126376 (by decide) (by decide) h
  have h := raw_advance Raw112.raw126888 (by decide) (by decide) h
  have h := raw_advance Raw112.raw127400 (by decide) (by decide) h
  have h := raw_advance Raw112.raw127912 (by decide) (by decide) h
  have h := raw_advance Raw112.raw128424 (by decide) (by decide) h
  have h := raw_advance Raw112.raw128936 (by decide) (by decide) h
  have h := raw_advance Raw112.raw129448 (by decide) (by decide) h
  have h := raw_advance Raw112.raw129960 (by decide) (by decide) h
  have h := raw_advance Raw112.raw130472 (by decide) (by decide) h
  have h := raw_advance Raw112.raw130984 (by decide) (by decide) h
  have h := raw_advance Raw112.raw131496 (by decide) (by decide) h
  have h := raw_advance Raw112.raw132008 (by decide) (by decide) h
  have h := raw_advance Raw112.raw132520 (by decide) (by decide) h
  have h := raw_advance Raw112.raw133032 (by decide) (by decide) h
  have h := raw_advance Raw112.raw133544 (by decide) (by decide) h
  have h := raw_advance Raw112.raw134056 (by decide) (by decide) h
  have h := raw_advance Raw112.raw134568 (by decide) (by decide) h
  have h := raw_advance Raw112.raw135080 (by decide) (by decide) h
  have h := raw_advance Raw112.raw135592 (by decide) (by decide) h
  have h := raw_advance Raw112.raw136104 (by decide) (by decide) h
  have h := raw_advance Raw112.raw136616 (by decide) (by decide) h
  have h := raw_advance Raw112.raw137128 (by decide) (by decide) h
  have h := raw_advance Raw112.raw137640 (by decide) (by decide) h
  have h := raw_advance Raw112.raw138152 (by decide) (by decide) h
  have h := raw_advance Raw112.raw138664 (by decide) (by decide) h
  have h := raw_advance Raw112.raw139176 (by decide) (by decide) h
  have h := raw_advance Raw112.raw139688 (by decide) (by decide) h
  have h := raw_advance Raw112.raw140200 (by decide) (by decide) h
  have h := raw_advance Raw112.raw140712 (by decide) (by decide) h
  have h := raw_advance Raw112.raw141224 (by decide) (by decide) h
  have h := raw_advance Raw112.raw141736 (by decide) (by decide) h
  exact h
theorem partial142248 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 142248) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger142248 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
