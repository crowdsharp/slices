import BregmanMincDag.Specs
import BregmanMincDag.PermanentSupportAdapter
import BregmanMincDag.KraftBranchingWitness
import BregmanMincDag.UniformRankJensenAdapter
import BregmanMincDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → ℕ),
    1 ≤ n →
    (∀ i j : Fin n, A i j = 0 ∨ A i j = 1) →
    (∀ i : Fin n, 1 ≤ ∑ j : Fin n, A i j) →
    (((∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i) : ℕ) : ℝ)) ≤
      ∏ i : Fin n, ((Nat.factorial (∑ j : Fin n, A i j) : ℝ) ^ ((1 : ℝ) / ((∑ j : Fin n, A i j : ℕ) : ℝ)))

theorem target_theorem : target_conjecture :=
  BregmanMincDag.ReductionGate.reduction_gate_ok
    BregmanMincDag.PermanentSupportAdapter.permanent_support_ok
    BregmanMincDag.KraftBranchingWitness.kraft_branching_ok
    BregmanMincDag.UniformRankJensenAdapter.uniform_rank_jensen_ok

#print axioms target_theorem

end SharpBounds
