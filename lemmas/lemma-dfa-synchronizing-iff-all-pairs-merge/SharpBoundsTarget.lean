import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Pairwise State-Merging Characterization of Synchronizing Automata (Pair Length ≤ C(n,2) ⟹ Reset ≤ (n−1)C(n,2)) (`lemma-dfa-synchronizing-iff-all-pairs-merge`): Iteratively picking two distinct remaining active states and applying a word of length ≤ B that merges them reduces |S| from n to 1 in at most n − 1 merges. -/
def lemma_dfa_synchronizing_iff_all_pairs_merge_spec : Prop :=
  ∀ (n k B : ℕ) (δ : Fin k → Fin n → Fin n),
    1 ≤ n →
    (∀ p q : Fin n, p ≠ q →
      ∃ (L : ℕ) (w : Fin L → Fin k),
        L ≤ B ∧ (List.ofFn w).foldl (fun s a => δ a s) p = (List.ofFn w).foldl (fun s a => δ a s) q) →
    ∃ (L : ℕ) (w : Fin L → Fin k) (q_star : Fin n),
      L ≤ (n - 1) * B ∧
      ∀ q : Fin n, (List.ofFn w).foldl (fun s a => δ a s) q = q_star


private def runWord {n k : ℕ} (δ : Fin k → Fin n → Fin n) (w : List (Fin k)) (q : Fin n) := w.foldl (fun z a => δ a z) q
private def moved {n k : ℕ} (δ : Fin k → Fin n → Fin n) (w : List (Fin k)) (S : Finset (Fin n)) := S.image (runWord δ w)

private theorem resetWith {n k : ℕ} (δ : Fin k → Fin n → Fin n) (B : ℕ → ℕ)
    (shrink : ∀ S : Finset (Fin n),1 < S.card → ∃ u : List (Fin k),
      u.length ≤ B (S.card-2) ∧ (moved δ u S).card < S.card)
    (S : Finset (Fin n)) (hs : S.Nonempty) :
    ∃ (u : List (Fin k)) (z : Fin n),u.length ≤ ∑ j ∈ Finset.range (S.card-1),B j ∧ ∀ q∈S,runWord δ u q=z := by
  classical
  by_cases h : 1 < S.card
  · obtain ⟨u,hu,hd⟩ := shrink S h
    let T := moved δ u S
    have ht : T.Nonempty := hs.image _
    obtain ⟨v,z,hv,hz⟩ := resetWith δ B shrink T ht
    refine ⟨u++v,z,?_,?_⟩
    · have hsub : Finset.range (T.card-1) ⊆ Finset.range (S.card-2) := Finset.range_mono (by change (moved δ u S).card-1 ≤ S.card-2; omega)
      have hm := Finset.sum_le_sum_of_subset_of_nonneg (f:=B) hsub (fun _ _ _ => Nat.zero_le _)
      rw [show S.card-1 = (S.card-2)+1 by omega,Finset.sum_range_succ,List.length_append]
      omega
    · intro q hq
      exact (List.foldl_append ..).trans (hz _ (Finset.mem_image_of_mem _ hq))
  · obtain ⟨z,hz⟩ := hs
    exact ⟨[],z,Nat.zero_le _,fun q hq => Finset.card_le_one.mp (by omega : S.card≤1) q hq z hz⟩
termination_by S.card

private theorem decrease {n k : ℕ} (δ : Fin k → Fin n → Fin n) (u : List (Fin k)) {S : Finset (Fin n)}
    {p q : Fin n} (hp : p∈S) (hq : q∈S) (hne : p≠q) (he : runWord δ u p = runWord δ u q) :
    (moved δ u S).card < S.card := by
  apply lt_of_le_of_ne Finset.card_image_le
  exact fun h => hne ((Finset.card_image_iff.mp h) hp hq he)

theorem target_lemma : lemma_dfa_synchronizing_iff_all_pairs_merge_spec := by
  intro n k B δ hn merge
  have shrink (S : Finset (Fin n)) (h : 1<S.card) := Finset.one_lt_card.mp h
  have step (S : Finset (Fin n)) (h : 1<S.card) : ∃ u : List (Fin k),u.length ≤ B ∧ (moved δ u S).card < S.card := by
    obtain ⟨p,hp,q,hq,hne⟩ := shrink S h
    obtain ⟨L,w,hl,he⟩ := merge p q hne
    exact ⟨List.ofFn w,by simpa using hl,decrease δ _ hp hq hne he⟩
  obtain ⟨u,z,hu,hz⟩ := resetWith δ (fun _ => B) step Finset.univ ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  exact ⟨u.length,u.get,z,by simpa using hu,fun q => by simpa [runWord] using hz q (Finset.mem_univ _)⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
