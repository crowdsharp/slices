import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Exact 5-Element 3-AP-Free Subset {1, 2, 6, 7, 9} ⊆ {1,…,9} (`lemma-roth-3ap-witness-n9`):
    Exhibits the sharp 5-element 3-AP-free subset {1, 2, 6, 7, 9} of {1,…,9}, proving r₃(9) ≥ 5. -/
def lemma_roth_3ap_witness_n9_spec : Prop :=
  let A : Finset ℕ := {1, 2, 6, 7, 9}
  (∀ x ∈ A, 1 ≤ x ∧ x ≤ 9) ∧
  (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) ∧
  A.card = 5

theorem target_lemma : lemma_roth_3ap_witness_n9_spec := by
  dsimp [lemma_roth_3ap_witness_n9_spec]
  refine ⟨?_,?_,by decide⟩
  · intro x hx
    simp at hx
    omega
  · intro a ha b hb c hc h
    simp at ha hb hc
    omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
