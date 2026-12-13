import PlunneckeRuzsaDag.Specs
import PlunneckeRuzsaDag.RuzsaDifferenceTriangleWitness
import PlunneckeRuzsaDag.NegatedSetDifferenceCardAdapter
import PlunneckeRuzsaDag.RuzsaDirectSelfDifferenceBoundWitness
import PlunneckeRuzsaDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (U V W : Finset ℤ),
    let sub := fun X Y : Finset ℤ => (X.product Y).image (fun p => p.1 - p.2)
    V.card * (sub U W).card ≤ (sub U V).card * (sub V W).card) ∧
  (∀ (A B : Finset ℤ) (K : ℝ),
    A.Nonempty → B.Nonempty →
    (((A.product B).image (fun p => p.1 + p.2)).card : ℝ) ≤ K * (A.card : ℝ) →
    ((((B.product B).image (fun p => p.1 - p.2)).card : ℝ)) ≤ (K ^ 2) * (A.card : ℝ))

example : target_conjecture = PlunneckeRuzsaDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  PlunneckeRuzsaDag.ReductionGate.reduction_gate_ok
    PlunneckeRuzsaDag.RuzsaDifferenceTriangleWitness.ruzsa_diff_triangle_ok
    PlunneckeRuzsaDag.RuzsaDirectSelfDifferenceBoundWitness.ruzsa_self_diff_k2_ok

end SharpBounds
