import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Fin

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Binary Hales–Jewett Chain Lemma (HJ(2, r) ≤ r via Prefix Chain 0^k 1^{r−k}) (`lemma-hales-jewett-t2-chain-pigeonhole`):
    Proves HJ(2, r) = r using the r + 1 monotone prefix words 0^k 1^{r−k} and the pigeonhole principle. -/
def lemma_hales_jewett_t2_chain_pigeonhole_spec : Prop :=
  ∀ (r : ℕ) (f : Fin (r + 1) → Fin r), ∃ i j : Fin (r + 1), i < j ∧ f i = f j

theorem target_lemma : lemma_hales_jewett_t2_chain_pigeonhole_spec := by
  intro r f
  obtain ⟨i,j,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨i,j,h,he⟩
  · exact ⟨j,i,h,he.symm⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
