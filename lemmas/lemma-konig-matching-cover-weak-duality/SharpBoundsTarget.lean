/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_konig_matching_cover_weak_duality/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Kőnig Bipartite Matching vs. Vertex-Cover Weak Duality (|M| ≤ |C_L| + |C_R|) (`lemma-konig-matching-cover-weak-duality`): Proves every k-edge matching in a bipartite graph is upper-bounded by the cardinality of any bipartite vertex cover (C_L, C_R). -/
def lemma_konig_matching_cover_weak_duality_spec : Prop :=
  ∀ (m n k : ℕ) (E : Fin m → Fin n → Prop) (L : Fin k → Fin m) (R : Fin k → Fin n)
    (CL : Finset (Fin m)) (CR : Finset (Fin n)),
    Function.Injective L → Function.Injective R →
    (∀ t : Fin k, E (L t) (R t)) →
    (∀ u : Fin m, ∀ v : Fin n, E u v → u ∈ CL ∨ v ∈ CR) →
    k ≤ CL.card + CR.card

private theorem coverCard {m n k : ℕ} (E : Fin m → Fin n → Prop) (L : Fin k → Fin m)
    (R : Fin k → Fin n) (CL : Finset (Fin m)) (CR : Finset (Fin n))
    (hL : Function.Injective L) (hR : Function.Injective R)
    (he : ∀ t, E (L t) (R t)) (hc : ∀ u v, E u v → u ∈ CL ∨ v ∈ CR) :
    k ≤ CL.card + CR.card := by
  let A := (Finset.univ : Finset (Fin k)).filter (fun t => L t ∈ CL)
  let B := (Finset.univ : Finset (Fin k)).filter (fun t => L t ∉ CL)
  have hA : A.card ≤ CL.card := by
    apply Finset.card_le_card_of_injOn L _ hL.injOn
    intro t ht
    exact (Finset.mem_filter.mp ht).2
  have hB : B.card ≤ CR.card := by
    apply Finset.card_le_card_of_injOn R _ hR.injOn
    intro t ht
    exact (hc (L t) (R t) (he t)).resolve_left (Finset.mem_filter.mp ht).2
  have hcard : A.card + B.card = k := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  omega

theorem target_lemma : lemma_konig_matching_cover_weak_duality_spec := by
  intro m n k E L R CL CR hL hR he hc
  exact coverCard E L R CL CR hL hR he hc

#print axioms target_lemma

end CrowdSharp.Lemmas
