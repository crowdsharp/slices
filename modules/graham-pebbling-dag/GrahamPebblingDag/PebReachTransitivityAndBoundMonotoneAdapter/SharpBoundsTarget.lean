import GrahamPebblingDag.Specs

namespace GrahamPebblingDag.PebReachTransitivityAndBoundMonotoneAdapter

open Specs

/-- Concatenate two pebbling sequences and lift a valid pebble threshold. -/
theorem peb_reach_trans_mono_ok : PebReachTransitivityAndBoundMonotoneAdapterSpec := by
  constructor
  · intro V adj f g h hfg hgh
    induction hfg with
    | refl => exact hgh
    | step _ _ _ u v huv hu hstep _ ih => exact PebReach.step _ _ _ u v huv hu hstep (ih hgh)
  · intro V inst adj P P' hP hle f r hf
    exact hP f r (hle.trans hf)

#print axioms peb_reach_trans_mono_ok

end GrahamPebblingDag.PebReachTransitivityAndBoundMonotoneAdapter
