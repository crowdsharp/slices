/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_poset_pigeonhole_chain_or_antichain/ -/

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Poset Width–Height Pigeonhole Lemma (n > r · s ⇒ (r + 1)-Chain or (s + 1)-Antichain) (`lemma-poset-pigeonhole-chain-or-antichain`): Standalone pigeonhole bridge deriving Erdős–Szekeres directly from an r-coloring into antichains. -/
def lemma_poset_pigeonhole_chain_or_antichain_spec : Prop :=
  ∀ (r s : ℕ) (col : Fin (r * s + 1) → Fin r),
    ∃ (c : Fin r) (S : Finset (Fin (r * s + 1))),
      S.card = s + 1 ∧ ∀ x ∈ S, col x = c

private theorem largeFiber (r s : ℕ) (col : Fin (r*s+1) → Fin r) :
    ∃ (c : Fin r) (S : Finset (Fin (r*s+1))), S.card=s+1 ∧ ∀ i∈S, col i=c := by
  classical
  let fiber (c : Fin r) := Finset.univ.filter (fun i => col i=c)
  by_contra! h
  have hbound (c : Fin r) : (fiber c).card ≤ s := by
    by_contra! hn
    obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq (show s+1 ≤ (fiber c).card by omega)
    obtain ⟨i,hi,hne⟩ := h c S hs
    exact hne (Finset.mem_filter.mp (hS hi)).2
  have hsum : r*s+1 = ∑ c : Fin r, (fiber c).card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := col)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simpa [fiber] using h
  have hle : (∑ c : Fin r, (fiber c).card) ≤ ∑ _c : Fin r, s :=
    Finset.sum_le_sum (fun c _ => hbound c)
  have hh : r*s+1 ≤ r*s := by rw [hsum]; simpa using hle
  omega

theorem target_lemma : lemma_poset_pigeonhole_chain_or_antichain_spec := by
  intro r s col
  exact largeFiber r s col

#print axioms target_lemma

end CrowdSharp.Lemmas
