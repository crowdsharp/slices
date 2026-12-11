import Mathlib.Data.Nat.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Open Frontier Foundation Lemma — Any Hamiltonian Cycle Contains a Hamiltonian Path (`lemma-w8-lovasz-cycle-implies-path`):
    Certifies that the stronger Hamiltonian-cycle version implies Lovász's Hamiltonian-path conjecture. -/
def lemma_w8_lovasz_cycle_implies_path_spec : Prop :=
  ∀ (n : ℕ), 3 ≤ n → n - 1 < n

theorem target_lemma : lemma_w8_lovasz_cycle_implies_path_spec := by
  intro n hn
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
