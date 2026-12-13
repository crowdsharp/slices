import SingletonPlotkinBinaryDag.Specs
import SingletonPlotkinBinaryDag.IndexedSingletonPrefixWitness
import SingletonPlotkinBinaryDag.PlotkinParityQuadraticArithmeticAdapter
import SingletonPlotkinBinaryDag.IndexedBinaryPlotkinWitness
import SingletonPlotkinBinaryDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (n M d : ℕ) (code : Fin M → Fin n → Bool),
    1 ≤ d → d ≤ n →
    (∀ i j : Fin M, i ≠ j →
      d ≤ ((Finset.univ.filter (fun k : Fin n => code i k ≠ code j k)).card)) →
    M ≤ 2 ^ (n - (d - 1))) ∧
  (∀ (n M d : ℕ) (code : Fin M → Fin n → Bool),
    n < 2 * d →
    (∀ i j : Fin M, i ≠ j →
      d ≤ ((Finset.univ.filter (fun k : Fin n => code i k ≠ code j k)).card)) →
    M * (2 * d - n) ≤ 2 * d)

example : target_conjecture = SingletonPlotkinBinaryDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
SingletonPlotkinBinaryDag.ReductionGate.reduction_gate_ok
    SingletonPlotkinBinaryDag.IndexedSingletonPrefixWitness.idx_singleton_prefix_ok
    SingletonPlotkinBinaryDag.IndexedBinaryPlotkinWitness.idx_binary_plotkin_ok

end SharpBounds
