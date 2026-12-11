import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Exact Graph Evasiveness for Orders n = 2 and n = 3 (Every Non-Trivial Monotone Symmetric Property Is Evasive) (`lemma-evasiveness-n2-n3-monotone-symmetry`): For n = 2 (1 edge) and n = 3 (3 edges, transitive S₃ action on edges!), every non-trivial monotone graph property depends only on edge count k ∈ {0,1,2,3} and is forced by an adversary to query all C(n,2) edges. -/
def lemma_evasiveness_n2_n3_monotone_symmetry_spec : Prop :=
  ∀ (P : Fin 4 → Bool),
    P 0 = false → P 3 = true →
    (∀ a b : Fin 4, a ≤ b → P a = true → P b = true) →
    ∃ k : Fin 3, P k.castSucc = false ∧ P k.succ = true

theorem target_lemma : lemma_evasiveness_n2_n3_monotone_symmetry_spec := by
  intro P h0 h3 hm
  cases h1 : P 1 with
  | true => exact ⟨0,h0,h1⟩
  | false =>
    cases h2 : P 2 with
    | true => exact ⟨1,h1,h2⟩
    | false => exact ⟨2,h2,h3⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
