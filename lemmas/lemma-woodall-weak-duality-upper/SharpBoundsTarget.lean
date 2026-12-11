/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_woodall_weak_duality_upper/ -/

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Finset.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Woodall Dijoin-Packing Weak Duality Upper Bound (ν_dijoin ≤ τ_dicut) (`lemma-woodall-weak-duality-upper`): Every dijoin in a disjoint family J₁..J_k must use a distinct arc from any fixed minimum dicut D of size τ, immediately forcing k ≤ τ. -/
def lemma_woodall_weak_duality_upper_spec : Prop :=
  ∀ (m k : ℕ) (J : Fin k → Finset (Fin m)) (D : Finset (Fin m)),
    (∀ r s : Fin k, r ≠ s → Disjoint (J r) (J s)) →
    (∀ r : Fin k, (J r ∩ D).Nonempty) →
    k ≤ D.card

theorem target_lemma : lemma_woodall_weak_duality_upper_spec := by
  intro m k J D hd hhit
  let f (r : Fin k) : D := ⟨(hhit r).choose, (Finset.mem_inter.mp (hhit r).choose_spec).2⟩
  have hinj : Function.Injective f := by
    intro r s hrs
    by_contra hne
    have heq : (hhit r).choose = (hhit s).choose := congrArg Subtype.val hrs
    exact Finset.disjoint_left.mp (hd r s hne) (Finset.mem_inter.mp (hhit r).choose_spec).1
      (by rw [heq]; exact (Finset.mem_inter.mp (hhit s).choose_spec).1)
  simpa using Fintype.card_le_of_injective f hinj

#print axioms target_lemma

end CrowdSharp.Lemmas
