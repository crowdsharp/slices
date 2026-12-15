import MaxflowMincutDualityDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped Classical

namespace MaxflowMincutDualityDag.ResidualClosedCutSaturationWitness


theorem residual_cut_sat_ok : MaxflowMincutDualityDag.Specs.ResidualClosedCutSaturationWitnessSpec := by
  intro n cap flow S hcap hclose
  have hedge (u) (hu : u ∈ S) (v) (hv : v ∈ Finset.univ \ S) :
      flow u v = cap u v ∧ flow v u = 0 := by
    have h := (Finset.mem_sdiff.mp hv).2
    exact ⟨le_antisymm (hcap u v).2 (le_of_not_gt fun hlt => h (hclose u hu v (Or.inl hlt))),
      le_antisymm (le_of_not_gt fun hpos => h (hclose u hu v (Or.inr hpos))) (hcap v u).1⟩
  have hforward : (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, flow u v) =
      ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, cap u v :=
    Finset.sum_congr rfl fun u hu =>
      Finset.sum_congr rfl fun v hv => (hedge u hu v hv).1
  have hbackward : (∑ u ∈ Finset.univ \ S, ∑ v ∈ S, flow u v) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    exact Finset.sum_eq_zero fun v hv => (hedge v hv u hu).2
  rw [hforward, hbackward, sub_zero]

end MaxflowMincutDualityDag.ResidualClosedCutSaturationWitness
