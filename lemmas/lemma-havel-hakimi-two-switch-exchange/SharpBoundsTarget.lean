/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_havel_hakimi_two_switch_exchange/ -/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Havel–Hakimi 2-Switch Exchange Lemma (Preserving All Vertex Degrees While Connecting u* to Top-Degree Neighbors) (`lemma-havel-hakimi-two-switch-exchange`): If u is adjacent to y but not to higher-degree vertex x (deg(x) ≥ deg(y)), pigeonhole finds z ∉ {u, x, y} adjacent to x and non-adjacent to y, enabling a degree-preserving 2-switch (u,y),(x,z) ↦ (u,x),(y,z)! -/
def lemma_havel_hakimi_two_switch_exchange_spec : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (u x y : Fin n),
    u ≠ x → u ≠ y → x ≠ y →
    (∀ a : Fin n, adj a a = false) →
    (∀ a b : Fin n, adj a b = adj b a) →
    adj u y = true → adj u x = false →
    (Finset.univ.filter (fun v => adj y v = true)).card ≤
      (Finset.univ.filter (fun v => adj x v = true)).card →
    ∃ z : Fin n, z ≠ u ∧ z ≠ x ∧ z ≠ y ∧ adj x z = true ∧ adj y z = false

theorem target_lemma : lemma_havel_hakimi_two_switch_exchange_spec := by
  intro n adj u x y hux huy hxy hl hs ha hb hd
  let N (v : Fin n) := Finset.univ.filter (fun z => adj v z=true)
  let X := (N x).erase y
  let Y := (N y).erase x
  have hxu : adj x u=false := (hs u x).symm.trans hb
  have hyu : adj y u=true := (hs u y).symm.trans ha
  have hnot : u∉X := by simp [X,N,hxu]
  have hyes : u∈Y := by simp [Y,N,hyu,hux]
  have hcard : Y.card ≤ X.card := by
    change (N y).card ≤ (N x).card at hd
    by_cases h : adj x y=true
    · have h₁ : y∈N x := by simp [N,h]
      have h₂ : x∈N y := by simp [N,← hs x y,h]
      exact (by simp only [X,Y,Finset.card_erase_of_mem h₁,Finset.card_erase_of_mem h₂]; omega)
    · have h₁ : y∉N x := by simpa [N] using h
      have h₂ : x∉N y := by simpa [N,← hs x y] using h
      simpa only [X,Y,Finset.erase_eq_of_notMem h₁,Finset.erase_eq_of_notMem h₂] using hd
  have h_exists : ∃ z ∈ X, z∉Y := by
    by_contra! hn
    have he := Finset.eq_of_subset_of_card_le (show X⊆Y from fun z hz => hn z hz) hcard
    exact hnot (he.symm ▸ hyes)
  obtain ⟨z,hX,hY⟩ := h_exists
  have hzy := (Finset.mem_erase.mp hX).1
  have hzx : adj x z=true := (Finset.mem_filter.mp (Finset.mem_erase.mp hX).2).2
  have hz' : z≠x := by rintro rfl; rw [hl] at hzx; contradiction
  refine ⟨z,fun e => hnot (e ▸ hX),hz',hzy,hzx,?_⟩
  cases he : adj y z
  · rfl
  · exact (hY (Finset.mem_erase.mpr ⟨hz',Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩)).elim

#print axioms target_lemma

end CrowdSharp.Lemmas
