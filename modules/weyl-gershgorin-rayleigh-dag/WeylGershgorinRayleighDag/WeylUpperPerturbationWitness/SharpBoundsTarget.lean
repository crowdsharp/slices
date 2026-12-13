import WeylGershgorinRayleighDag.Specs
import Mathlib.Tactic.Linarith

namespace WeylGershgorinRayleighDag.WeylUpperPerturbationWitness

theorem weyl_upper_pert_ok : Specs.WeylUpperPerturbationWitnessSpec := by
  intro n A E u v M hu hmax herr
  have h := hmax u hu
  have he := (abs_le.mp (herr u hu)).2
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  linarith

#print axioms weyl_upper_pert_ok
end WeylGershgorinRayleighDag.WeylUpperPerturbationWitness
