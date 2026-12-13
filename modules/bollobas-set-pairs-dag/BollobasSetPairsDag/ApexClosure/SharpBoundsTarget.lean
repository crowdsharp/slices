/- CrowdSharp Constructive Sub-DAG Sink Module: `BollobasSetPairsDag.ApexClosure`
   Role: Top-level .olean assembly sink importing BollobasSetPairsDag building blocks to close summit-bollobas-two-families-skew-cross
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import BollobasSetPairsDag.Specs
import BollobasSetPairsDag.PermutationSeparationEventsDisjointWitness
import BollobasSetPairsDag.DisjointPairSeparationPermCountWitness
import BollobasSetPairsDag.DisjointPermEventsFractionLeOneAdapter
import BollobasSetPairsDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (N m : ℕ) (A B : Fin m → Finset (Fin N)),
    (∀ i : Fin m, Disjoint (A i) (B i)) →
    (∀ i j : Fin m, i ≠ j → ((A i) ∩ (B j)).Nonempty) →
    (∑ i : Fin m, (1 : ℝ) / (Nat.choose ((A i).card + (B i).card) (A i).card : ℝ)) ≤ 1

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `BollobasSetPairsDag.*` modules:
theorem target_theorem : target_conjecture :=
  BollobasSetPairsDag.ReductionGate.reduction_gate_ok
    BollobasSetPairsDag.PermutationSeparationEventsDisjointWitness.perm_sep_disjoint_ok
    BollobasSetPairsDag.DisjointPairSeparationPermCountWitness.disjoint_pair_perm_cnt_ok
    BollobasSetPairsDag.DisjointPermEventsFractionLeOneAdapter.disjoint_perm_frac_ok

#print axioms target_theorem

end SharpBounds
