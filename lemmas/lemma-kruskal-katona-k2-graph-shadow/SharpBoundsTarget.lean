/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_kruskal_katona_k2_graph_shadow/ -/

import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Kruskal–Katona k = 2 Base Case: m-Vertex Complete Graph Minimizes Vertex Shadow of C(m, 2) Edges (`lemma-kruskal-katona-k2-graph-shadow`): If a 2-uniform hypergraph (simple graph) has at least C(m, 2) edges, its covered vertex shadow V_cov satisfies C(|V_cov|, 2) ≥ |F| ≥ C(m, 2), forcing |V_cov| ≥ m. -/
def lemma_kruskal_katona_k2_graph_shadow_spec : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))),
    2 ≤ m → m ≤ n →
    (∀ A ∈ F, A.card = 2) →
    Nat.choose m 2 ≤ F.card →
    let shadow := (Finset.univ.powersetCard 1).filter (fun B => ∃ A ∈ F, B ⊆ A)
    m ≤ shadow.card

private theorem vertex_shadow (n : ℕ) (E : Finset (Finset (Fin n)))
    (he : ∀ e ∈ E, e.card = 2) :
    E.card ≤ (((Finset.univ.powersetCard 1).filter
      (fun v => ∃ e ∈ E, v ⊆ e)).card).choose 2 := by
  let V := E.biUnion id
  let S := (Finset.univ.powersetCard 1).filter (fun v => ∃ e ∈ E, v ⊆ e)
  have hf : S = V.image (fun x => {x}) := by
    ext w
    constructor
    · intro hw
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.1 hw
      obtain ⟨x,rfl⟩ := Finset.card_eq_one.1 (Finset.mem_powersetCard.1 h₁).2
      obtain ⟨e,he,hsub⟩ := h₂
      exact Finset.mem_image.2 ⟨x, Finset.mem_biUnion.2 ⟨e,he,hsub (by simp)⟩, rfl⟩
    · intro hw
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨e,he,hxe⟩ := Finset.mem_biUnion.1 hx
      exact Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by simp⟩,
        e,he,Finset.singleton_subset_iff.2 hxe⟩
  have hc : S.card = V.card := by
    rw [hf, Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_inj.1 h)]
  have hs : E ⊆ V.powersetCard 2 := by
    intro e hm
    exact Finset.mem_powersetCard.2 ⟨fun v hv => Finset.mem_biUnion.2 ⟨e,hm,hv⟩, he e hm⟩
  change E.card ≤ S.card.choose 2
  rw [hc, ← Finset.card_powersetCard]
  exact Finset.card_le_card hs

theorem target_lemma : lemma_kruskal_katona_k2_graph_shadow_spec := by
  intro n m F hm _ hF hf
  let S := (Finset.univ.powersetCard 1).filter (fun v => ∃ e ∈ F, v ⊆ e)
  change m ≤ S.card
  have hcap : m.choose 2 ≤ S.card.choose 2 := hf.trans (vertex_shadow n F hF)
  by_contra! h
  have hb : S.card.choose 2 ≤ (m-1).choose 2 := Nat.choose_le_choose _ (by omega)
  have hh : (m-1).choose 2 < m.choose 2 := by
    have hm' : m = (m-1)+1 := by omega
    conv_rhs => rw [hm']
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    change (m-1).choose 2 < (m-1)+(m-1).choose 2
    omega
  exact (hb.trans_lt hh).not_ge hcap

#print axioms target_lemma

end CrowdSharp.Lemmas
