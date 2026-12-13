import MaxflowMincutDualityDag.Specs
import MaxflowMincutDualityDag.CutNetFluxConservationWitness
import MaxflowMincutDualityDag.WeakFlowCutInequalityAdapter
import MaxflowMincutDualityDag.ResidualClosedCutSaturationWitness
import MaxflowMincutDualityDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (s t : Fin n) (cap flow : Fin n → Fin n → ℝ) (S : Finset (Fin n)),
    s ∈ S → t ∉ S →
    (∀ u v : Fin n, 0 ≤ flow u v ∧ flow u v ≤ cap u v) →
    (∀ u : Fin n, u ≠ s → u ≠ t → (∑ v : Fin n, flow u v) = (∑ v : Fin n, flow v u)) →
    let val_f := (∑ v : Fin n, flow s v) - (∑ v : Fin n, flow v s)
    let cut_c := ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, cap u v
    (val_f = (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, flow u v) - (∑ u ∈ Finset.univ \ S, ∑ v ∈ S, flow u v)) ∧
    (val_f ≤ cut_c) ∧
    ((∀ u ∈ S, ∀ v : Fin n, (flow u v < cap u v ∨ 0 < flow v u) → v ∈ S) → val_f = cut_c)

example : target_conjecture = MaxflowMincutDualityDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
MaxflowMincutDualityDag.ReductionGate.reduction_gate_ok
    MaxflowMincutDualityDag.CutNetFluxConservationWitness.cut_net_flux_ok
    MaxflowMincutDualityDag.WeakFlowCutInequalityAdapter.weak_flow_cut_ok
    MaxflowMincutDualityDag.ResidualClosedCutSaturationWitness.residual_cut_sat_ok

end SharpBounds
