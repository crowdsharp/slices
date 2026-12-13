/- CrowdSharp Constructive Sub-DAG Sink Module: `TuranCaroWeiDag.ApexClosure`
   Role: Top-level .olean assembly sink importing TuranCaroWeiDag building blocks to close summit-turan-caro-wei-extremal
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import TuranCaroWeiDag.Specs
import TuranCaroWeiDag.CaroWeiGreedyMinDegreeWitness
import TuranCaroWeiDag.ReciprocalDegreeCauchySchwarzAdapter
import TuranCaroWeiDag.CliqueFreeTuranQuadraticEdgeWitness
import TuranCaroWeiDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    ∃ I : Finset (Fin n),
      (∀ u ∈ I, ∀ v ∈ I, adj u v = false) ∧
      (∑ u : Fin n, (1 : ℝ) / (((Finset.univ.filter (fun v : Fin n => adj u v = true)).card : ℝ) + 1)) ≤ (I.card : ℝ)) ∧
  (∀ (r n : ℕ) (adj : Fin n → Fin n → Bool),
    1 ≤ r →
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (¬ ∃ K : Finset (Fin n), K.card = r + 1 ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → adj u v = true) →
    r * ((Finset.univ.filter (fun e : Fin n × Fin n => adj e.1 e.2 = true)).card) ≤ (r - 1) * (n ^ 2))

theorem target_theorem : target_conjecture :=
  TuranCaroWeiDag.ReductionGate.reduction_gate_ok
    TuranCaroWeiDag.CaroWeiGreedyMinDegreeWitness.caro_wei_greedy_ok
    TuranCaroWeiDag.CliqueFreeTuranQuadraticEdgeWitness.clique_free_turan_ok

#print axioms target_theorem

end SharpBounds
