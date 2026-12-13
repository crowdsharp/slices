import PlotkinSingletonConversesDag.Specs
import PlotkinSingletonConversesDag.ColumnBitSplitQuadraticCapAdapter
import PlotkinSingletonConversesDag.BinaryPlotkinFinsetConverseWitness
import PlotkinSingletonConversesDag.QarySingletonPrefixConverseWitness
import PlotkinSingletonConversesDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (n d : ℕ) (C : Finset (Fin n → Bool)),
    n < 2 * d →
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card) →
    C.card * (2 * d - n) ≤ 2 * d) ∧
  (∀ (q n d : ℕ) (C : Finset (Fin n → Fin q)),
    1 ≤ q → 1 ≤ d → d ≤ n + 1 →
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card) →
    C.card ≤ q ^ (n + 1 - d))

example : target_conjecture = PlotkinSingletonConversesDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
PlotkinSingletonConversesDag.ReductionGate.reduction_gate_ok
    PlotkinSingletonConversesDag.BinaryPlotkinFinsetConverseWitness.binary_plotkin_finset_ok
    PlotkinSingletonConversesDag.QarySingletonPrefixConverseWitness.qary_singleton_prefix_ok

end SharpBounds
