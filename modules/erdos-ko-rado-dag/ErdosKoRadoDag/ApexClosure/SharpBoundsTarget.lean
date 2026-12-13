/- CrowdSharp Constructive Sub-DAG Sink Module: `ErdosKoRadoDag.ApexClosure`
   Role: Top-level .olean assembly sink importing ErdosKoRadoDag building blocks to close summit-erdos-ko-rado-intersecting-ksets
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import ErdosKoRadoDag.Specs
import ErdosKoRadoDag.KatonaCyclicWindowAtMostKWitness
import ErdosKoRadoDag.FixedKSetCyclicPermCountWitness
import ErdosKoRadoDag.BinomialStarFactorialIdentityAdapter
import ErdosKoRadoDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n k : ℕ) (F : Finset (Finset (Fin n))),
    1 ≤ k → 2 * k ≤ n →
    (∀ A ∈ F, A.card = k) →
    (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) →
    F.card ≤ Nat.choose (n - 1) (k - 1)

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `ErdosKoRadoDag.*` modules:
theorem target_theorem : target_conjecture :=
  ErdosKoRadoDag.ReductionGate.reduction_gate_ok
    ErdosKoRadoDag.KatonaCyclicWindowAtMostKWitness.katona_cyclic_window_ok
    ErdosKoRadoDag.FixedKSetCyclicPermCountWitness.fixed_kset_perm_cnt_ok
    ErdosKoRadoDag.BinomialStarFactorialIdentityAdapter.binom_star_fact_id_ok

#print axioms target_theorem

end SharpBounds
