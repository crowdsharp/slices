import KonigHallBipartiteDag.Specs
import KonigHallBipartiteDag.KonigMatchingCoverWeakDualityWitness
import KonigHallBipartiteDag.BipartiteNeighborhoodDoubleCountAdapter
import KonigHallBipartiteDag.RegularBipartiteHallExpansionWitness
import KonigHallBipartiteDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (m n k : ℕ) (E : Fin m → Fin n → Prop) (L : Fin k → Fin m) (R : Fin k → Fin n)
     (CL : Finset (Fin m)) (CR : Finset (Fin n)),
    Function.Injective L → Function.Injective R →
    (∀ t : Fin k, E (L t) (R t)) →
    (∀ u : Fin m, ∀ v : Fin n, E u v → u ∈ CL ∨ v ∈ CR) →
    k ≤ CL.card + CR.card) ∧
  (∀ (m n d : ℕ) (E : Fin m → Fin n → Prop) [DecidableRel E] (S : Finset (Fin m)),
    1 ≤ d →
    (∀ u : Fin m, ((Finset.univ.filter (fun v : Fin n => E u v)).card) = d) →
    (∀ v : Fin n, ((Finset.univ.filter (fun u : Fin m => E u v)).card) = d) →
    S.card ≤ ((Finset.univ.filter (fun v : Fin n => ∃ u ∈ S, E u v)).card))

example : target_conjecture = KonigHallBipartiteDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  KonigHallBipartiteDag.ReductionGate.reduction_gate_ok
    KonigHallBipartiteDag.KonigMatchingCoverWeakDualityWitness.konig_weak_duality_ok
    KonigHallBipartiteDag.RegularBipartiteHallExpansionWitness.regular_hall_exp_ok

end SharpBounds
