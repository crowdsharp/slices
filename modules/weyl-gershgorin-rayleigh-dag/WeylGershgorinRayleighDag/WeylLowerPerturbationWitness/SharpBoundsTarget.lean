import WeylGershgorinRayleighDag.Specs
import Mathlib.Tactic.Linarith

namespace WeylGershgorinRayleighDag.WeylLowerPerturbationWitness

theorem weyl_lower_pert_ok : Specs.WeylLowerPerturbationWitnessSpec := by
  intro n A E u v M hv hmax herr
  have h := hmax v hv
  have he := (abs_le.mp (herr v hv)).1
  simp only [mul_add, add_mul, Finset.sum_add_distrib] at h ⊢
  linarith

#print axioms weyl_lower_pert_ok
end WeylGershgorinRayleighDag.WeylLowerPerturbationWitness
