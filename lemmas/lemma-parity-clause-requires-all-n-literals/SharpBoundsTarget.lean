import Mathlib.Data.Finset.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Parity Total-Sensitivity Clause Lemma (No Cube of Dimension ≥ 1 Is Monochromatic for PARITY_n) (`lemma-parity-clause-requires-all-n-literals`): Proves that flipping any single bit flips the parity of {i : x_i = true}, so every implicant or falsifying clause of n-bit Parity must specify all n variables and therefore covers at most 1 input out of 2^{n−1} falsifying inputs. -/
def lemma_parity_clause_requires_all_n_literals_spec : Prop :=
  ∀ {n : ℕ} (S : Finset (Fin n)) (i : Fin n),
    ((if i ∈ S then S.erase i else insert i S).card % 2) ≠ (S.card % 2)

theorem target_lemma : lemma_parity_clause_requires_all_n_literals_spec := by
  intro n S i
  by_cases h : i ∈ S
  · rw [if_pos h]
    have e := Finset.card_erase_add_one h
    omega
  · rw [if_neg h, Finset.card_insert_of_notMem h]
    omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
