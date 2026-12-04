import Pass112.Band289704
import Pass112.Transport
import Pass112.Data306088
namespace Subcubic.Pass112
open Pass110 Pass111 Oppermann
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem ledger322472 : FineValid 322472 ⟨44259298343520315,44259298892340186,12683771542514776700,12683771628223235441,561440948034545674305153985519990624,true⟩ := by
  have h := ledger306088
  have h := raw_advance Raw112.raw306088 (by decide) (by decide) h
  have h := raw_advance Raw112.raw306600 (by decide) (by decide) h
  have h := raw_advance Raw112.raw307112 (by decide) (by decide) h
  have h := raw_advance Raw112.raw307624 (by decide) (by decide) h
  have h := raw_advance Raw112.raw308136 (by decide) (by decide) h
  have h := raw_advance Raw112.raw308648 (by decide) (by decide) h
  have h := raw_advance Raw112.raw309160 (by decide) (by decide) h
  have h := raw_advance Raw112.raw309672 (by decide) (by decide) h
  have h := raw_advance Raw112.raw310184 (by decide) (by decide) h
  have h := raw_advance Raw112.raw310696 (by decide) (by decide) h
  have h := raw_advance Raw112.raw311208 (by decide) (by decide) h
  have h := raw_advance Raw112.raw311720 (by decide) (by decide) h
  have h := raw_advance Raw112.raw312232 (by decide) (by decide) h
  have h := raw_advance Raw112.raw312744 (by decide) (by decide) h
  have h := raw_advance Raw112.raw313256 (by decide) (by decide) h
  have h := raw_advance Raw112.raw313768 (by decide) (by decide) h
  have h := raw_advance Raw112.raw314280 (by decide) (by decide) h
  have h := raw_advance Raw112.raw314792 (by decide) (by decide) h
  have h := raw_advance Raw112.raw315304 (by decide) (by decide) h
  have h := raw_advance Raw112.raw315816 (by decide) (by decide) h
  have h := raw_advance Raw112.raw316328 (by decide) (by decide) h
  have h := raw_advance Raw112.raw316840 (by decide) (by decide) h
  have h := raw_advance Raw112.raw317352 (by decide) (by decide) h
  have h := raw_advance Raw112.raw317864 (by decide) (by decide) h
  have h := raw_advance Raw112.raw318376 (by decide) (by decide) h
  have h := raw_advance Raw112.raw318888 (by decide) (by decide) h
  have h := raw_advance Raw112.raw319400 (by decide) (by decide) h
  have h := raw_advance Raw112.raw319912 (by decide) (by decide) h
  have h := raw_advance Raw112.raw320424 (by decide) (by decide) h
  have h := raw_advance Raw112.raw320936 (by decide) (by decide) h
  have h := raw_advance Raw112.raw321448 (by decide) (by decide) h
  have h := raw_advance Raw112.raw321960 (by decide) (by decide) h
  exact h
theorem partial322472 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 322472) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 ledger322472 rfl hz (by exact_mod_cast hr) hu huz
end Subcubic.Pass112
