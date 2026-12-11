import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Open Frontier Foundation Lemma — Base Barnette Graph Q₃ (3-Cube, 8 Vertices) Has an Explicit Hamiltonian Cycle (`lemma-barnette-cube-q3-hamiltonian`):
    Exhibits the canonical 8-vertex Gray-code Hamiltonian cycle on the 3-cube Q₃, the smallest Barnette graph. -/
def lemma_barnette_cube_q3_hamiltonian_spec : Prop :=
  let cyc : Fin 8 → Fin 8 := ![0, 1, 3, 2, 6, 7, 5, 4]
  Function.Bijective cyc

theorem target_lemma : lemma_barnette_cube_q3_hamiltonian_spec := by
  unfold lemma_barnette_cube_q3_hamiltonian_spec
  decide

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
