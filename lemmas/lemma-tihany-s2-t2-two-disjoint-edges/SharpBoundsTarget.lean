/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_tihany_s2_t2_two_disjoint_edges/ -/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Erdős–Lovász Tihany (s, t) = (2, 2) Theorem: Every 3-Chromatic Triangle-Free Graph Contains Two Vertex-Disjoint Edges! (`lemma-tihany-s2-t2-two-disjoint-edges`): If every two edges of a simple graph G shared a vertex, G would be either a star K_{1,m} (2-colorable!) or a triangle K₃ (ω = 3!); thus every K₃-free graph with χ(G) ≥ 3 contains two vertex-disjoint edges e₁, e₂, immediately proving Tihany for (s, t) = (2, 2)! -/
def lemma_tihany_s2_t2_two_disjoint_edges_spec : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (¬ ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ adj a b = true ∧ adj b c = true ∧ adj a c = true) →
    (¬ ∃ col : Fin n → Bool, ∀ u v : Fin n, adj u v = true → col u ≠ col v) →
    ∃ a b c d : Fin n,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      adj a b = true ∧ adj c d = true

theorem target_lemma : lemma_tihany_s2_t2_two_disjoint_edges_spec := by
  intro n adj hloop hsym htriangle hcolor
  by_contra hno
  have loop_ne (a b) (h : adj a b = true) : a ≠ b := by
    rintro rfl
    simp [hloop] at h
  have meet (a b c d) (hab : adj a b = true) (hcd : adj c d = true) :
      a=c ∨ a=d ∨ b=c ∨ b=d := by
    by_contra! h
    exact hno ⟨a,b,c,d,loop_ne a b hab,h.1,h.2.1,h.2.2.1,h.2.2.2,loop_ne c d hcd,hab,hcd⟩
  have notstar (a : Fin n) : ∃ c d : Fin n, adj c d = true ∧ c ≠ a ∧ d ≠ a := by
    by_contra! h
    apply hcolor
    refine ⟨fun v => decide (v=a), ?_⟩
    intro c d hcd he
    have hh := loop_ne c d hcd
    by_cases hc : c = a
    · have hd : d ≠ a := fun h => hh (hc.trans h.symm)
      simp [hc,hd] at he
    · have hd : d = a := h c d hcd hc
      simp [hc,hd] at he
  obtain ⟨a,b,hab⟩ : ∃ a b, adj a b = true := by
    by_contra! h
    exact hcolor ⟨fun _ => false, fun a b hab => (h a b hab).elim⟩
  have habne := loop_ne a b hab
  obtain ⟨u,v,huv,hua,hva⟩ := notstar a
  have hbuv : b=u ∨ b=v := by
    rcases meet a b u v hab huv with h | h | h | h
    · exact (hua h.symm).elim
    · exact (hva h.symm).elim
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨c,hbc,hca,hcb⟩ : ∃ c, adj b c = true ∧ c ≠ a ∧ c ≠ b := by
    rcases hbuv with h | h
    · exact ⟨v,by rw [h]; exact huv,hva,fun he => loop_ne u v huv (h.symm.trans he.symm)⟩
    · exact ⟨u,by rw [h]; exact (hsym v u).trans huv,hua,fun he => loop_ne u v huv (he.trans h)⟩
  obtain ⟨x,y,hxy,hxb,hyb⟩ := notstar b
  have haxy : a=x ∨ a=y := by
    rcases meet a b x y hab hxy with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hxb h.symm).elim
    · exact (hyb h.symm).elim
  obtain ⟨d,had,hdb⟩ : ∃ d, adj a d = true ∧ d ≠ b := by
    rcases haxy with h | h
    · exact ⟨y,by rw [h]; exact hxy,hyb⟩
    · exact ⟨x,by rw [h]; exact (hsym y x).trans hxy,hxb⟩
  have hdc : d=c := by
    rcases meet a d b c had hbc with h | h | h | h
    · exact (habne h).elim
    · exact (hca h.symm).elim
    · exact (hdb h).elim
    · exact h
  exact htriangle ⟨a,b,c,habne,hcb.symm,hca.symm,hab,hbc,hdc ▸ had⟩

#print axioms target_lemma

end CrowdSharp.Lemmas
