import TwosatKromSccDag.Specs
import TwosatKromSccDag.SatisfiableImpliesNoContradictorySccWitness
import TwosatKromSccDag.SkewSymmetricContrapositiveWalkAdapter
import TwosatKromSccDag.NoContradictorySccImpliesSatisfiableWitness
import TwosatKromSccDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n m : ℕ) (c₁ c₂ : Fin m → Fin n × Bool),
    let neg : Fin n × Bool → Fin n × Bool := fun lit => (lit.1, !lit.2)
    let evalLit : (Fin n → Bool) → Fin n × Bool → Bool := fun σ lit => (σ lit.1 == lit.2)
    let step : Fin n × Bool → Fin n × Bool → Prop :=
      fun u v => ∃ r : Fin m, (u = neg (c₁ r) ∧ v = c₂ r) ∨ (u = neg (c₂ r) ∧ v = c₁ r)
    ((∃ σ : Fin n → Bool, ∀ r : Fin m, evalLit σ (c₁ r) = true ∨ evalLit σ (c₂ r) = true) ↔
     (∀ i : Fin n, ¬ (Relation.ReflTransGen step (i, true) (i, false) ∧
                      Relation.ReflTransGen step (i, false) (i, true))))

example : target_conjecture = TwosatKromSccDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  TwosatKromSccDag.ReductionGate.reduction_gate_ok
    TwosatKromSccDag.SatisfiableImpliesNoContradictorySccWitness.sat_no_contra_scc_ok
    TwosatKromSccDag.NoContradictorySccImpliesSatisfiableWitness.no_contra_scc_sat_ok

end SharpBounds
