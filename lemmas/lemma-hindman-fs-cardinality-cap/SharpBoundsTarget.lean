import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Finite-Sums Set of k Generators Has Cardinality at Most 2^k − 1 (Exact for 2^j) (`lemma-hindman-fs-cardinality-cap`):
    Certifies that the set of nonempty finite subsets of k generators has exact cardinality 2^k − 1. -/
def lemma_hindman_fs_cardinality_cap_spec : Prop :=
  ∀ k : ℕ, ((Finset.univ : Finset (Finset (Fin k))).filter Finset.Nonempty).card = 2 ^ k - 1

theorem target_lemma : lemma_hindman_fs_cardinality_cap_spec := by
  intro k
  let S := (Finset.univ : Finset (Finset (Fin k)))
  have hfilter : (S.filter fun s => ¬s.Nonempty) = {∅} := by
    ext s
    simp [S,Finset.not_nonempty_iff_eq_empty]
  have h := S.card_filter_add_card_filter_not Finset.Nonempty
  rw [hfilter,Finset.card_singleton] at h
  have hc : S.card = 2^k := by simp [S,Fintype.card_finset]
  rw [hc] at h
  change (S.filter Finset.Nonempty).card = _
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
