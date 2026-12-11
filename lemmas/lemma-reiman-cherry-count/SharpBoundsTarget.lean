/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma_reiman_cherry_count/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card

namespace CrowdSharp.Lemmas

/-- Reiman Cherry-Counting Inequality for C_4-Free Graphs -/
noncomputable def lemma_reiman_cherry_count_spec : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (¬ ∃ a b c d : Fin n, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      adj a b = true ∧ adj b c = true ∧ adj c d = true ∧ adj d a = true) →
    (∑ v : Fin n,
      let d := (Finset.univ.filter (fun u : Fin n => adj v u = true)).card
      d * (d - 1)) ≤ n * (n - 1)

open scoped BigOperators

private theorem cherry_count {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (N : α → Finset β) (unique : ∀ {u v : α} {x y : β}, x ≠ y →
      x ∈ N u → y ∈ N u → x ∈ N v → y ∈ N v → u = v) :
    (∑ u, (N u).card * ((N u).card - 1)) ≤ Fintype.card β * (Fintype.card β - 1) := by
  have card_offDiag (s : Finset β) : s.offDiag.card = s.card * (s.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  let S := Finset.univ.sigma fun u => (N u).offDiag
  let T := (Finset.univ : Finset β).offDiag
  have h : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun p : Sigma (fun _ : α => β × β) => p.2) ?_ ?_
    · rintro ⟨u, x, y⟩ hu
      change ⟨u, (x, y)⟩ ∈ S at hu
      have hxy := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hu).2
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hxy.2.2⟩
    · rintro ⟨u, x, y⟩ hu ⟨v, z, w⟩ hv he
      change ⟨u, (x, y)⟩ ∈ S at hu
      change ⟨v, (z, w)⟩ ∈ S at hv
      change (x, y) = (z, w) at he
      cases he
      have hu' := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hu).2
      have hv' := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hv).2
      have huv := unique hu'.2.2 hu'.1 hu'.2.1 hv'.1 hv'.2.1
      cases huv
      rfl
  simpa only [S, T, Finset.card_sigma, card_offDiag, Finset.card_univ] using h

theorem target_lemma : lemma_reiman_cherry_count_spec := by
  intro n adj loop symm hfree
  let N (u : Fin n) := Finset.univ.filter (fun v : Fin n => adj u v = true)
  have unique : ∀ {u v x y : Fin n}, x ≠ y →
      x ∈ N u → y ∈ N u → x ∈ N v → y ∈ N v → u = v := by
    intro u v x y hxy hux huy hvx hvy
    have ux := (Finset.mem_filter.mp hux).2
    have uy := (Finset.mem_filter.mp huy).2
    have vx := (Finset.mem_filter.mp hvx).2
    have vy := (Finset.mem_filter.mp hvy).2
    have ne_of_adj {a b : Fin n} (h : adj a b = true) : a ≠ b := by
      rintro rfl
      rw [loop] at h
      contradiction
    by_contra huv
    exact hfree ⟨u, x, v, y, ne_of_adj ux, huv, ne_of_adj uy, (ne_of_adj vx).symm,
      hxy, ne_of_adj vy, ux, (symm x v).trans vx, vy, (symm y u).trans uy⟩
  simpa only [Fintype.card_fin, N] using cherry_count N unique

#print axioms target_lemma

end CrowdSharp.Lemmas
