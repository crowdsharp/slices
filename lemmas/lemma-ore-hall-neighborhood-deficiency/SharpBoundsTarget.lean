/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_ore_hall_neighborhood_deficiency/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Ore's Bipartite Matching Deficiency Inequality (k + |S| ≤ m + |N(S)|) (`lemma-ore-hall-neighborhood-deficiency`): Proves Ore's quantitative generalization of Hall's condition: a subset S with deficiency |S| − |N(S)| = δ caps every matching at size m − δ. -/
def lemma_ore_hall_neighborhood_deficiency_spec : Prop :=
  ∀ (m n k : ℕ) (E : Fin m → Fin n → Prop) [DecidableRel E]
    (L : Fin k → Fin m) (R : Fin k → Fin n) (S : Finset (Fin m)),
    Function.Injective L → Function.Injective R →
    (∀ t : Fin k, E (L t) (R t)) →
    k + S.card ≤ m + ((Finset.univ.filter (fun v : Fin n => ∃ u ∈ S, E u v)).card)

theorem target_lemma : lemma_ore_hall_neighborhood_deficiency_spec := by
  intro m n k E _ L R S hL hR he
  let A := (Finset.univ : Finset (Fin k)).filter (fun t => L t ∈ S)
  let B := (Finset.univ : Finset (Fin k)).filter (fun t => L t ∉ S)
  let N := (Finset.univ : Finset (Fin n)).filter (fun v => ∃ u ∈ S, E u v)
  have hA : A.card ≤ N.card := by
    apply Finset.card_le_card_of_injOn R _ hR.injOn
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, L t, (Finset.mem_filter.mp ht).2, he t⟩
  have hB : B.card ≤ ((Finset.univ : Finset (Fin m)) \ S).card := by
    apply Finset.card_le_card_of_injOn L _ hL.injOn
    intro t ht
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin] at hB
  have hS : S.card ≤ m := by simpa using Finset.card_le_card (Finset.subset_univ S)
  have hcard : A.card + B.card = k := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  change k + S.card ≤ m + N.card
  omega

#print axioms target_lemma

end CrowdSharp.Lemmas
