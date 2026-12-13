import ErdosNesetrilStrongDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ErdosNesetrilStrongDag.GreedyTwoDeltaSquaredStrongEdgeWitness
open ErdosNesetrilStrongDag.Specs

attribute [local instance] Classical.propDecidable

private theorem finiteGreedy {V : Type} [Fintype V] (R : V → V → Prop) (m : ℕ)
    (hm : 0 < m) (hSymm : ∀ x y, R x y → R y x) (hIrrefl : ∀ x, ¬ R x x)
    (hBound : ∀ x, (Finset.univ.filter (R x)).card < m) :
    ∃ c : V → Fin m, ∀ x y, R x y → c x ≠ c y := by
  classical
  have stage (s : Finset V) : ∃ c : V → Fin m, ∀ x ∈ s, ∀ y ∈ s, R x y → c x ≠ c y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0, hm⟩, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨c, hc⟩ := ih
      let bad := (s.filter (R a)).image c
      have hsub : s.filter (R a) ⊆ Finset.univ.filter (R a) :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      have hbad : bad.card < (Finset.univ : Finset (Fin m)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact (Finset.card_image_le.trans (Finset.card_le_card hsub)).trans_lt (hBound a)
      obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
      refine ⟨fun x => if x = a then z else c x, ?_⟩
      intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with hxa | hx
      · subst x
        rcases hy with hya | hy
        · subst y
          exact False.elim (hIrrefl a hxy)
        · have hya : y ≠ a := fun he => ha (he ▸ hy)
          have hbad' : c y ∈ bad := Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨hy, hxy⟩)
          simpa [hya] using (fun he : z = c y => hz (he.symm ▸ hbad'))
      · have hxa : x ≠ a := fun he => ha (he ▸ hx)
        rcases hy with hya | hy
        · subst y
          have hbad' : c x ∈ bad :=
            Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨hx, hSymm _ _ hxy⟩)
          simpa [hxa] using (fun he : c x = z => hz (he ▸ hbad'))
        · have hya : y ≠ a := fun he => ha (he ▸ hy)
          simpa [hxa, hya] using hc x hx y hy hxy
  obtain ⟨c, hc⟩ := stage Finset.univ
  exact ⟨c, fun x y => hc x (Finset.mem_univ x) y (Finset.mem_univ y)⟩

private abbrev Edge (n : ℕ) := {q : Fin n × Fin n // q.1 < q.2}

private def related {n : ℕ} (adj : Fin n → Fin n → Bool) (a b : Edge n) : Prop :=
  a ≠ b ∧ adj a.val.1 a.val.2 = true ∧ adj b.val.1 b.val.2 = true ∧ IsStrongEdgeConflict adj a b

private theorem conflictSymm {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hs : ∀ u v, adj u v = adj v u) (a b : Edge n) :
    IsStrongEdgeConflict adj a b → IsStrongEdgeConflict adj b a := by
  unfold IsStrongEdgeConflict
  rw [hs b.val.1 a.val.1, hs b.val.1 a.val.2, hs b.val.2 a.val.1, hs b.val.2 a.val.2]
  grind

private theorem orientInjective {n : ℕ} (s : Finset (Fin n)) :
    Function.Injective (fun e : Edge n =>
      (if e.val.1 ∈ s then ⟨e.val.1, e.val.2⟩ else ⟨e.val.2, e.val.1⟩ :
        Σ _ : Fin n, Fin n)) := by
  intro a b h
  have h1 := congrArg Sigma.fst h
  have h2 := congrArg (fun z : Σ _ : Fin n, Fin n => z.2) h
  by_cases ha : a.val.1 ∈ s <;> by_cases hb : b.val.1 ∈ s <;>
    simp only [ha, hb, ite_true, ite_false] at h1 h2
  · exact Subtype.ext (Prod.ext h1 h2)
  · exact False.elim ((not_lt_of_ge (h1 ▸ h2 ▸ a.property).le) b.property)
  · exact False.elim ((not_lt_of_ge (h1 ▸ h2 ▸ a.property).le) b.property)
  · exact Subtype.ext (Prod.ext h2 h1)

private theorem neighborBound {n Δ : ℕ} (hΔ : 1 ≤ Δ)
    (adj : Fin n → Fin n → Bool) (hs : ∀ u v, adj u v = adj v u)
    (hdeg : ∀ u, (Finset.univ.filter (fun v => adj u v = true)).card ≤ Δ)
    (e : Edge n) :
    (Finset.univ.filter (related adj e)).card < 2 * Δ ^ 2 := by
  classical
  by_cases he : adj e.val.1 e.val.2 = true
  · let A (u : Fin n) := Finset.univ.filter (fun v => adj u v = true)
    let front := A e.val.1 ∪ A e.val.2
    let slots := front.sigma A
    let reserved : Σ _ : Fin n, Fin n := ⟨e.val.1, e.val.2⟩
    have hfront {u v : Fin n} (h : adj u v = true) : v ∈ A u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    have hlu : e.val.1 ∈ front := Finset.mem_union_right _ (hfront ((hs _ _).trans he))
    have hlv : e.val.2 ∈ front := Finset.mem_union_left _ (hfront he)
    have hreserved : reserved ∈ slots := Finset.mem_sigma.mpr ⟨hlu, hfront he⟩
    let f (a : Edge n) : Σ _ : Fin n, Fin n :=
      if a.val.1 ∈ front then ⟨a.val.1, a.val.2⟩ else ⟨a.val.2, a.val.1⟩
    have hf : Function.Injective f := orientInjective front
    have hfe : f e = reserved := by simp [f, hlu, reserved]
    have hle : (Finset.univ.filter (related adj e)).card ≤ (slots.erase reserved).card := by
      apply Finset.card_le_card_of_injOn f _ hf.injOn
      intro a ha
      have ⟨hne, _, haedge, hconf⟩ := (Finset.mem_filter.mp (show a ∈ _ from ha)).2
      have haz : a.val.1 ∈ front ∨ a.val.2 ∈ front := by
        rcases hconf with h | h | h | h | h | h | h | h
        · exact Or.inl (h ▸ hlu)
        · exact Or.inr (h ▸ hlu)
        · exact Or.inl (h ▸ hlv)
        · exact Or.inr (h ▸ hlv)
        · exact Or.inl (Finset.mem_union_left _ (hfront h))
        · exact Or.inr (Finset.mem_union_left _ (hfront h))
        · exact Or.inl (Finset.mem_union_right _ (hfront h))
        · exact Or.inr (Finset.mem_union_right _ (hfront h))
      refine Finset.mem_erase.mpr ⟨fun hh => hne (hf (hfe.trans hh.symm)), ?_⟩
      by_cases hu : a.val.1 ∈ front
      · simpa only [f, hu, ite_true] using
          (Finset.mem_sigma.mpr ⟨hu, hfront haedge⟩ : (⟨a.val.1, a.val.2⟩ : Σ _ : Fin n, Fin n) ∈ slots)
      · have hv := haz.resolve_left hu
        simpa only [f, hu, ite_false] using
          (Finset.mem_sigma.mpr ⟨hv, hfront ((hs _ _).trans haedge)⟩ :
            (⟨a.val.2, a.val.1⟩ : Σ _ : Fin n, Fin n) ∈ slots)
    have hfrontSize : front.card ≤ 2 * Δ :=
      (Finset.card_union_le _ _).trans (by have h := Nat.add_le_add (hdeg e.val.1) (hdeg e.val.2); change (A e.val.1).card + (A e.val.2).card ≤ Δ + Δ at h; omega)
    have hsize : slots.card ≤ 2 * Δ ^ 2 := calc
      _ = ∑ u ∈ front, (A u).card := Finset.card_sigma _ _
      _ ≤ ∑ _u ∈ front, Δ := Finset.sum_le_sum (fun u _ => hdeg u)
      _ = front.card * Δ := by simp
      _ ≤ (2 * Δ) * Δ := Nat.mul_le_mul_right _ hfrontSize
      _ = _ := by rw [pow_two, mul_assoc]
    have hnonempty : 0 < slots.card := Finset.card_pos.mpr ⟨reserved, hreserved⟩
    rw [Finset.card_erase_of_mem hreserved] at hle
    omega
  · have hzero : (Finset.univ.filter (related adj e)).card = 0 := by simp [related, he]
    rw [hzero]
    exact Nat.mul_pos (by decide) (Nat.pow_pos hΔ)

theorem greedy_2delta2_strong_ok : GreedyTwoDeltaSquaredStrongEdgeWitnessSpec := by
  intro n Δ adj hΔ _ hs hdeg
  obtain ⟨c, hc⟩ := finiteGreedy (related adj) (2 * Δ ^ 2)
    (Nat.mul_pos (by decide) (Nat.pow_pos hΔ))
    (fun a b h => ⟨h.1.symm, h.2.2.1, h.2.1, conflictSymm adj hs a b h.2.2.2⟩)
    (fun _ h => h.1 rfl) (neighborBound hΔ adj hs hdeg)
  exact ⟨c, fun a b hne ha hb h => hc a b ⟨hne, ha, hb, h⟩⟩

end ErdosNesetrilStrongDag.GreedyTwoDeltaSquaredStrongEdgeWitness

#print axioms ErdosNesetrilStrongDag.GreedyTwoDeltaSquaredStrongEdgeWitness.greedy_2delta2_strong_ok
