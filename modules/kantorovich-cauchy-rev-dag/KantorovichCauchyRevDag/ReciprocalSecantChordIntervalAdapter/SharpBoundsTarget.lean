import KantorovichCauchyRevDag.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KantorovichCauchyRevDag.ReciprocalSecantChordIntervalAdapter

theorem recip_secant_chord_ok : Specs.ReciprocalSecantChordIntervalAdapterSpec := by
  intro t m M hm hmt htM
  apply (div_le_div_iff₀ (hm.trans_le hmt) (mul_pos hm (hm.trans_le (hmt.trans htM)))).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hmt) (sub_nonneg.mpr htM)]

#print axioms recip_secant_chord_ok
end KantorovichCauchyRevDag.ReciprocalSecantChordIntervalAdapter
