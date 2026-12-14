import SiegelZerosDag.Specs
import SiegelZerosDag.InducedToPrimitiveStripZerosAdapter
import SiegelZerosDag.OneLineDirichletNonvanishingWitness
import SiegelZerosDag.UpperHalfStripToFullStripSymmetryAdapter
import SiegelZerosDag.PrimitiveRightHalfStripSiegelGate
import Main

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  SiegelZerosDag.Specs.ApexTargetSpec

theorem target_theorem : target_conjecture :=
  SiegelZerosDag.PrimitiveRightHalfStripSiegelGate.prim_right_strip_siegel_gate_ok
    SiegelZerosDag.InducedToPrimitiveStripZerosAdapter.induced_to_prim_strip_zero_ok
    SiegelZerosDag.UpperHalfStripToFullStripSymmetryAdapter.right_half_to_full_strip_grh_ok
    (fun d _ ψ s _ _ hs_half hs1 =>
      LFunction_ne_zero_of_half_lt_re d ψ s hs_half
        (Or.inr (by intro h; subst h; simp at hs1)))

#print axioms target_theorem

end SharpBounds
