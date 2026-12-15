/- CrowdSharp Constructive Sub-DAG Sink Module: `CuckooHallOrientDag.ApexClosure`
   Role: Top-level .olean assembly sink importing CuckooHallOrientDag building blocks to close summit-cuckoo-hashing-bipartite-orientability
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import CuckooHallOrientDag.Specs
import CuckooHallOrientDag.InjectiveSlotImpliesSubsetDensityWitness
import CuckooHallOrientDag.SubsetDensityToHallNeighborhoodAdapter
import CuckooHallOrientDag.HallConditionImpliesInjectiveTwoChoiceWitness
import CuckooHallOrientDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n m : ℕ) (h1 h2 : Fin m → Fin n),
    (∃ slot : Fin m → Fin n,
      Function.Injective slot ∧ ∀ e : Fin m, slot e = h1 e ∨ slot e = h2 e) ↔
    (∀ S : Finset (Fin n),
      (Finset.univ.filter (fun e : Fin m => h1 e ∈ S ∧ h2 e ∈ S)).card ≤ S.card)

theorem target_theorem : target_conjecture :=
  CuckooHallOrientDag.ReductionGate.reduction_gate_ok
    CuckooHallOrientDag.InjectiveSlotImpliesSubsetDensityWitness.inj_slot_density_ok
    CuckooHallOrientDag.SubsetDensityToHallNeighborhoodAdapter.density_to_hall_ok
    CuckooHallOrientDag.HallConditionImpliesInjectiveTwoChoiceWitness.hall_two_choice_inj_ok

#print axioms target_theorem

end SharpBounds
