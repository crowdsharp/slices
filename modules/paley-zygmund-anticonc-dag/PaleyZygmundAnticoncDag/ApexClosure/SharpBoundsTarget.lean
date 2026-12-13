import PaleyZygmundAnticoncDag.Specs
import PaleyZygmundAnticoncDag.SubThresholdExpectationSplitWitness
import PaleyZygmundAnticoncDag.SubsetWeightedCauchySchwarzWitness
import PaleyZygmundAnticoncDag.SquareAndDivideRatioAdapter
import PaleyZygmundAnticoncDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (p Z : Fin n → ℝ) (θ : ℝ),
    (∀ i : Fin n, 0 ≤ p i ∧ 0 ≤ Z i) →
    (∑ i : Fin n, p i = 1) →
    0 ≤ θ → θ ≤ 1 →
    0 < (∑ i : Fin n, p i * ((Z i) ^ 2)) →
    let μ := ∑ i : Fin n, p i * Z i
    (((1 - θ) ^ 2) * (μ ^ 2)) / (∑ i : Fin n, p i * ((Z i) ^ 2)) ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => θ * μ < Z i), p i)

example : target_conjecture = PaleyZygmundAnticoncDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
PaleyZygmundAnticoncDag.ReductionGate.reduction_gate_ok
    PaleyZygmundAnticoncDag.SubThresholdExpectationSplitWitness.sub_thresh_exp_split_ok
    PaleyZygmundAnticoncDag.SubsetWeightedCauchySchwarzWitness.subset_weighted_cs_ok
    PaleyZygmundAnticoncDag.SquareAndDivideRatioAdapter.sq_and_divide_pz_ok

end SharpBounds
