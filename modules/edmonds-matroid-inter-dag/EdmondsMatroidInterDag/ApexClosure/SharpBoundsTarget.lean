/- CrowdSharp Constructive Sub-DAG Sink Module: `EdmondsMatroidInterDag.ApexClosure`
   Role: Top-level .olean assembly sink importing EdmondsMatroidInterDag building blocks to close summit-edmonds-matroid-intersection-minimax
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import EdmondsMatroidInterDag.Specs
import EdmondsMatroidInterDag.MatroidWeakIntersectionDualityAdapter
import EdmondsMatroidInterDag.EmptyGroundSetMatroidEliminator
import EdmondsMatroidInterDag.EdmondsDeletionContractionMinimaxWitness
import EdmondsMatroidInterDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (r₁ r₂ : Finset (Fin n) → ℕ),
    r₁ ∅ = 0 → r₂ ∅ = 0 →
    (∀ X : Finset (Fin n), ∀ e : Fin n, r₁ X ≤ r₁ (insert e X) ∧ r₁ (insert e X) ≤ r₁ X + 1) →
    (∀ X : Finset (Fin n), ∀ e : Fin n, r₂ X ≤ r₂ (insert e X) ∧ r₂ (insert e X) ≤ r₂ X + 1) →
    (∀ X Y : Finset (Fin n), r₁ (X ∩ Y) + r₁ (X ∪ Y) ≤ r₁ X + r₁ Y) →
    (∀ X Y : Finset (Fin n), r₂ (X ∩ Y) + r₂ (X ∪ Y) ≤ r₂ X + r₂ Y) →
    ∃ (I U : Finset (Fin n)),
      r₁ I = I.card ∧ r₂ I = I.card ∧
      I.card = r₁ U + r₂ (Finset.univ \ U)

theorem target_theorem : target_conjecture :=
  EdmondsMatroidInterDag.ReductionGate.reduction_gate_ok
    EdmondsMatroidInterDag.MatroidWeakIntersectionDualityAdapter.matroid_weak_duality_ok
    EdmondsMatroidInterDag.EmptyGroundSetMatroidEliminator.empty_matroid_inter_ok
    EdmondsMatroidInterDag.EdmondsDeletionContractionMinimaxWitness.edmonds_del_contr_ok

#print axioms SharpBounds.target_theorem
end SharpBounds
