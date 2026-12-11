import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Ring.Parity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Mod-2 Cycle-Space Closure Under Symmetric Difference (XOR of Even-Degree Subgraphs Is Even-Degree) (`lemma-symm-diff-even-degree-eulerian`): Proves that the symmetric difference A Δ B of two even-cardinality edge subsets incident to x always has even cardinality. -/
def lemma_symm_diff_even_degree_eulerian_spec : Prop :=
  ∀ (m : ℕ) (A B : Finset (Fin m)),
    Even A.card → Even B.card →
    Even (symmDiff A B).card

theorem target_lemma : lemma_symm_diff_even_degree_eulerian_spec := by
  intro m A B ha hb
  have h₁ := Finset.card_sdiff_add_card_inter A B
  have h₂ := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B] at h₂
  change Even ((A \ B) ∪ (B \ A)).card
  rw [Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  rw [Nat.even_iff] at *
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
