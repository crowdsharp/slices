import CayleyHamilton2x2Dag.Specs
import CayleyHamilton2x2Dag.FinTwoProductExpansionAdapter
import CayleyHamilton2x2Dag.DiagonalEntryAnnihilationWitness
import CayleyHamilton2x2Dag.OffDiagonalEntryAnnihilationWitness
import CayleyHamilton2x2Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def tr2 {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : R := A 0 0 + A 1 1
def det2 {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : R := A 0 0 * A 1 1 - A 0 1 * A 1 0

def target_conjecture : Prop :=
  ∀ {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R),
    A * A - tr2 A • A + det2 A • (1 : Matrix (Fin 2) (Fin 2) R) = 0

theorem target_theorem : target_conjecture :=
  CayleyHamilton2x2Dag.ReductionGate.reduction_gate_ok
    CayleyHamilton2x2Dag.FinTwoProductExpansionAdapter.fin_two_product_expansion_ok
    CayleyHamilton2x2Dag.DiagonalEntryAnnihilationWitness.diagonal_annihilation_ok
    CayleyHamilton2x2Dag.OffDiagonalEntryAnnihilationWitness.off_diagonal_annihilation_ok

#print axioms target_theorem

end SharpBounds
