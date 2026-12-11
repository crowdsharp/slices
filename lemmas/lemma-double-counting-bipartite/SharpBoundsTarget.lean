/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma_double_counting_bipartite/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card

namespace CrowdSharp.Lemmas

/-- Kővári–Sós–Turán Bipartite Cherry Bound for z(m, n; 2, 2) -/
noncomputable def lemma_double_counting_bipartite_spec : Prop :=
  ∀ (m n : ℕ) (E : Finset (Fin m × Fin n)),
    (∀ u1 u2 : Fin m, ∀ v1 v2 : Fin n, u1 ≠ u2 → v1 ≠ v2 →
      ¬ ((u1, v1) ∈ E ∧ (u1, v2) ∈ E ∧ (u2, v1) ∈ E ∧ (u2, v2) ∈ E)) →
    (∑ u : Fin m,
      let d := (E.filter (fun e => e.1 = u)).card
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

theorem target_lemma : lemma_double_counting_bipartite_spec := by
  intro m n E hfree
  let N (u : Fin m) := Finset.univ.filter (fun v : Fin n => (u, v) ∈ E)
  have unique : ∀ {u v : Fin m} {x y : Fin n}, x ≠ y →
      x ∈ N u → y ∈ N u → x ∈ N v → y ∈ N v → u = v := by
    intro u v x y hxy hux huy hvx hvy
    by_contra huv
    exact hfree u v x y huv hxy
      ⟨(Finset.mem_filter.mp hux).2, (Finset.mem_filter.mp huy).2,
        (Finset.mem_filter.mp hvx).2, (Finset.mem_filter.mp hvy).2⟩
  have card_row (u : Fin m) : (E.filter (fun e => e.1 = u)).card = (N u).card := by
    refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
    · rintro ⟨a,b⟩ hab
      obtain ⟨he,rfl⟩ := Finset.mem_filter.mp hab
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd hbd
      exact Prod.ext ((Finset.mem_filter.mp hab).2.trans (Finset.mem_filter.mp hcd).2.symm) hbd
    · intro b hb
      exact ⟨(u,b), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2,rfl⟩, rfl⟩
  simpa only [card_row, Fintype.card_fin] using (show
    (∑ u, (N u).card * ((N u).card - 1)) ≤ n * (n - 1) by
    simpa only [Fintype.card_fin] using cherry_count N unique)

#print axioms target_lemma

end CrowdSharp.Lemmas
