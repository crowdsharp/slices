import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_chain_cover_antichain_weak_duality/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Dilworth Chain-Cover vs. Antichain Weak Duality (|A| ≤ K for K-Chain Cover & Antichain A) (`lemma-chain-cover-antichain-weak-duality`): Every chain contains at most one element of an antichain A, so any cover of a poset by K chains forces |A| ≤ K. -/
def lemma_chain_cover_antichain_weak_duality_spec : Prop :=
  ∀ (n K : ℕ) (le_rel : Fin n → Fin n → Prop) (chain_of : Fin n → Fin K) (A : Finset (Fin n)),
    (∀ u v : Fin n, chain_of u = chain_of v → (le_rel u v ∨ le_rel v u)) →
    (∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ le_rel u v ∧ ¬ le_rel v u) →
    A.card ≤ K

theorem target_lemma : lemma_chain_cover_antichain_weak_duality_spec := by
  classical
  intro n K le_rel chain_of A hchain hanti
  have hi : Set.InjOn chain_of (↑A : Set (Fin n)) := by
    intro u hu v hv huv
    by_contra hne
    obtain ⟨h₁, h₂⟩ := hanti u hu v hv hne
    exact (hchain u v huv).elim h₁ h₂
  have hcard := Finset.card_le_card_of_injOn (s := A) (t := Finset.univ) chain_of
    (fun _ _ => Finset.mem_univ _) hi
  simpa only [Finset.card_univ, Fintype.card_fin] using hcard

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
