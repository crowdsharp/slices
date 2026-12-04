import Mathlib
import V6FourthOrderStripCaps

namespace SharpBounds

def UnitHeightZeroCap (K actual : ℕ) : Prop :=
  actual ≤ K

end SharpBounds

namespace SharpBounds

open JacobsthalFormal

/-- The rational ordinate interval used in the archive's first strip estimate. -/
def firstOrdinateWindow : Set ℝ :=
  Set.Icc (141347251417 / 10 ^ 10) (141347251418 / 10 ^ 10)

/-- The largest zero count, with multiplicity, over the strip centers in the window. -/
noncomputable def firstWindowZeroCount : ℕ :=
  sSup (zetaCriticalStripZeroCount '' firstOrdinateWindow)

private theorem first_window_count_le {t : ℝ} (ht : t ∈ firstOrdinateWindow) :
    zetaCriticalStripZeroCount t ≤ 10 :=
  V6Transfer.fourth_strip_cap_gamma1 ht

theorem strip_count_le_firstWindowZeroCount {t : ℝ} (ht : t ∈ firstOrdinateWindow) :
    zetaCriticalStripZeroCount t ≤ firstWindowZeroCount := by
  apply le_csSup _ (Set.mem_image_of_mem _ ht)
  refine ⟨10, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact first_window_count_le hs

theorem target_bound : UnitHeightZeroCap 10 firstWindowZeroCount := by
  have hWindow : firstOrdinateWindow.Nonempty :=
    ⟨(141347251417 : ℝ) / 10 ^ 10, by norm_num [firstOrdinateWindow]⟩
  apply csSup_le (hWindow.image zetaCriticalStripZeroCount)
  rintro _ ⟨t, ht, rfl⟩
  exact first_window_count_le ht

end SharpBounds

#print axioms SharpBounds.target_bound
