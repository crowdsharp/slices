import BenjaminiHochbergDag.Specs
import BenjaminiHochbergDag.ZeroedCoordinateDominanceAdapter
import BenjaminiHochbergDag.SupAttainmentAdapter
import BenjaminiHochbergDag.LeaveOneOutThresholdWitness
import BenjaminiHochbergDag.ReductionGate

open scoped Classical

namespace SharpBounds

noncomputable def bhRejectCount {m : ℕ} (α : ℝ) (P : Fin m → ℝ) : ℕ :=
  (Finset.Icc 1 m).sup (fun k =>
    if k ≤ (Finset.univ.filter (fun j : Fin m => P j ≤ ((k : ℝ) / (m : ℝ)) * α)).card
    then k else 0)

def target_conjecture : Prop :=
  ∀ (m : ℕ), 1 ≤ m →
    ∀ (α : ℝ), 0 ≤ α → α ≤ 1 →
      ∀ (P : Fin m → ℝ) (i : Fin m),
        let P0 : Fin m → ℝ := Function.update P i 0
        let k0 : ℕ := bhRejectCount α P0
        (1 ≤ k0) ∧
        ((P i ≤ ((k0 : ℝ) / (m : ℝ)) * α) ↔
          (bhRejectCount α P = k0 ∧ P i ≤ ((bhRejectCount α P : ℝ) / (m : ℝ)) * α))

example : target_conjecture = BenjaminiHochbergDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  BenjaminiHochbergDag.ReductionGate.reduction_gate_ok
    BenjaminiHochbergDag.ZeroedCoordinateDominanceAdapter.zeroed_coordinate_dominance_ok
    BenjaminiHochbergDag.SupAttainmentAdapter.sup_attainment_ok
    BenjaminiHochbergDag.LeaveOneOutThresholdWitness.leave_one_out_threshold_ok

end SharpBounds
