/- CrowdSharp Constructive Sub-DAG Sink Module: `ElZaharSauerDag.ApexClosure`
   Role: Top-level .olean assembly sink importing ElZaharSauerDag building blocks to close summit-el-zahar-sauer-chromatic-product-four
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import ElZaharSauerDag.Specs
import ElZaharSauerDag.SmallColorsZeroOneTwoAdapter
import ElZaharSauerDag.ColorGraphHomomorphismAdapter
import ElZaharSauerDag.ExponentialGraphThreeChromaticWitness
import ElZaharSauerDag.ReductionGate

open scoped Classical

namespace SharpBounds

def isProperColoring {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (c : Fin n → Fin k) : Prop :=
  ∀ u v : Fin n, G.Adj u v → c u ≠ c v

def tensorProdGraph {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) :
    SimpleGraph (Fin n × Fin m) where
  Adj p q := G.Adj p.1 q.1 ∧ H.Adj p.2 q.2
  symm := ⟨fun p q h => ⟨G.symm.symm p.1 q.1 h.1, H.symm.symm p.2 q.2 h.2⟩⟩
  loopless := ⟨fun p h => G.loopless.irrefl p.1 h.1⟩

def target_conjecture : Prop :=
  ∀ (n m k : ℕ), k ≤ 3 →
    ∀ (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
      (¬ ∃ cG : Fin n → Fin k, isProperColoring G k cG) →
      (¬ ∃ cH : Fin m → Fin k, isProperColoring H k cH) →
      (¬ ∃ cP : Fin n × Fin m → Fin k,
        ∀ p q : Fin n × Fin m, G.Adj p.1 q.1 ∧ H.Adj p.2 q.2 → cP p ≠ cP q)

theorem target_theorem : target_conjecture :=
  ElZaharSauerDag.ReductionGate.reduction_gate_ok
    ElZaharSauerDag.SmallColorsZeroOneTwoAdapter.small_colors_012_ok
    ElZaharSauerDag.ColorGraphHomomorphismAdapter.color_graph_hom_ok
    ElZaharSauerDag.ExponentialGraphThreeChromaticWitness.exp_graph_three_chromatic_ok

#print axioms target_theorem

end SharpBounds
