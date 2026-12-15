import CayleyHamilton2x2Dag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
namespace CayleyHamilton2x2Dag.DiagonalEntryAnnihilationWitness
open CayleyHamilton2x2Dag.Specs
theorem diagonal_annihilation_ok : DiagonalEntryAnnihilationWitnessSpec := by
  intro R _ A
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, tr2, det2] <;> ring
#print axioms diagonal_annihilation_ok
end CayleyHamilton2x2Dag.DiagonalEntryAnnihilationWitness
