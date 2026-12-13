/- CrowdSharp Constructive Sub-DAG Sink Module: `TutteOneFactorDag.ApexClosure`
   Role: Top-level .olean assembly sink importing TutteOneFactorDag building blocks to close summit-tutte-berge-general-matching-deficiency
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import TutteOneFactorDag.Specs
import TutteOneFactorDag.PerfectMatchingImpliesTutteBarrierWitness
import TutteOneFactorDag.CompleteEvenGraphOneFactorAdapter
import TutteOneFactorDag.TutteBarrierImpliesPerfectMatchingWitness
import TutteOneFactorDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (m : ℕ) (adj : Fin (2 * m) → Fin (2 * m) → Bool),
    (∀ u : Fin (2 * m), adj u u = false) →
    (∀ u v : Fin (2 * m), adj u v = adj v u) →
    ((∃ σ : Equiv.Perm (Fin (2 * m)),
      (∀ u : Fin (2 * m), σ (σ u) = u ∧ adj u (σ u) = true)) ↔
     (∀ (U : Finset (Fin (2 * m))) (k : ℕ) (part : Fin k → Finset (Fin (2 * m))),
      (∀ i : Fin k, Disjoint (part i) U) →
      (∀ i j : Fin k, i ≠ j → Disjoint (part i) (part j)) →
      (∀ i : Fin k, ∀ x ∈ part i, ∀ y : Fin (2 * m), y ∉ U → y ∉ part i → adj x y = false) →
      (Finset.univ.filter (fun i : Fin k => (part i).card % 2 = 1)).card ≤ U.card))

theorem target_theorem : target_conjecture :=
  TutteOneFactorDag.ReductionGate.reduction_gate_ok
    TutteOneFactorDag.PerfectMatchingImpliesTutteBarrierWitness.pm_implies_tutte_ok
    TutteOneFactorDag.TutteBarrierImpliesPerfectMatchingWitness.tutte_implies_pm_ok

#print axioms SharpBounds.target_theorem
end SharpBounds
