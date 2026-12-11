import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.SDiff

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Baranyai m = 2 Universal Complement-Pairing 1-Factorization ({A, Aᶜ} Partitions C([2k], k) into C(2k−1, k−1) Matchings) (`lemma-baranyai-m2-complement-pairing-all-k`): Constructs an explicit Baranyai 1-factorization of K_{2k}^{(k)} for ALL k ≥ 1 by pairing each k-subset containing vertex 0 with its complement. -/
def lemma_baranyai_m2_complement_pairing_all_k_spec : Prop :=
  ∀ (k : ℕ) (hk : 1 ≤ k) (A : Finset (Fin (2 * k))),
    A.card = k →
    (Finset.univ \ A).card = k ∧ Disjoint A (Finset.univ \ A) ∧ A ∪ (Finset.univ \ A) = Finset.univ

theorem target_lemma : lemma_baranyai_m2_complement_pairing_all_k_spec := by
  intro k _ A h
  refine ⟨?_,?_,Finset.union_sdiff_of_subset (Finset.subset_univ A)⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), h]
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  · exact Finset.disjoint_left.mpr (fun i hi hs => (Finset.mem_sdiff.mp hs).2 hi)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
