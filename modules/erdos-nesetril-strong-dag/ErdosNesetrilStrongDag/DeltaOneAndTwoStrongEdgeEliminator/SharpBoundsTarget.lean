import ErdosNesetrilStrongDag.Specs
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace ErdosNesetrilStrongDag.DeltaOneAndTwoStrongEdgeEliminator


private theorem color_avoiding_neighbors {E : Type} [DecidableEq E] {k : ℕ}
    (bad : E → Finset E) (hsym : ∀ e f, f ∈ bad e → e ∈ bad f)
    (hbad : ∀ e, (bad e).card < k) (hloop : ∀ e, e ∉ bad e) (S : Finset E) :
    ∃ c : E → Fin k, ∀ e ∈ S, ∀ f ∈ S, f ∈ bad e → c e ≠ c f := by
  by_cases he : Nonempty E
  · obtain ⟨w⟩ := he
    have hk : 0 < k := (Nat.zero_le _).trans_lt (hbad w)
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0, hk⟩, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨c, hc⟩ := ih
      let used := ((bad a) ∩ s).image c
      have hu : used.card < k := Finset.card_image_le.trans_lt
        ((Finset.card_le_card Finset.inter_subset_left).trans_lt (hbad a))
      obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (t := (Finset.univ : Finset (Fin k))) (by simpa using hu)
      have hat (f : E) (hf : f ∈ s) (hbadf : f ∈ bad a) : b ≠ c f :=
        fun h => hb (Finset.mem_image.mpr ⟨f, Finset.mem_inter.mpr ⟨hbadf, hf⟩, h.symm⟩)
      refine ⟨Function.update c a b, ?_⟩
      intro e he f hf h
      rcases Finset.mem_insert.mp he with heq | he'
      · subst e
        rcases Finset.mem_insert.mp hf with hfq | hf'
        · subst f
          exact (hloop a h).elim
        · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hf' ha)] using hat f hf' h
      · rcases Finset.mem_insert.mp hf with hfq | hf'
        · subst f
          simpa [Function.update_of_ne (ne_of_mem_of_not_mem he' ha)] using
            (hat e he' (hsym _ _ h)).symm
        · simpa [Function.update_of_ne (ne_of_mem_of_not_mem he' ha),
            Function.update_of_ne (ne_of_mem_of_not_mem hf' ha)] using hc e he' f hf' h
  · exact ⟨fun x => (he ⟨x⟩).elim, fun e => (he ⟨e⟩).elim⟩
theorem delta12_strong_edge_ok : ErdosNesetrilStrongDag.Specs.DeltaOneAndTwoStrongEdgeEliminatorSpec := by
  classical
  intro n Δ adj hΔ hΔ₂ hloop hsym hdeg
  let E := {q : Fin n × Fin n // q.1 < q.2}
  let L (e : E) := e.val.1
  let R (e : E) := e.val.2
  let live (e : E) := adj (L e) (R e) = true
  let N (u : Fin n) := Finset.univ.filter (fun v => adj u v = true)
  let ends (u : Fin n) (e : E) := L e = u ∨ R e = u
  let I (u : Fin n) := Finset.univ.filter (fun e : E => live e ∧ ends u e)
  let J (u a : Fin n) := (I u).filter (fun e => ¬ ends a e)
  let around (a b : Fin n) := ((N a).erase b).biUnion (fun w => J w a)
  let bad (e : E) := Finset.univ.filter
    (fun f : E => e ≠ f ∧ live e ∧ live f ∧ Specs.IsStrongEdgeConflict adj e f)
  have memN (a b : Fin n) : b ∈ N a ↔ adj a b = true := by simp [N]
  have memI (u : Fin n) (f : E) : f ∈ I u ↔ live f ∧ ends u f := by simp [I]
  have byEnds (e f : E) (hl : L e = L f) (hr : R e = R f) : e = f :=
    Subtype.ext (Prod.ext hl hr)
  have cardI (u : Fin n) : (I u).card ≤ Δ := by
    apply (Finset.card_le_card_of_injOn (t := N u)
      (fun f : E => if L f = u then R f else L f) ?_ ?_).trans (hdeg u)
    · intro f hf
      obtain ⟨he, hs⟩ := (memI u f).mp hf
      change (if L f = u then R f else L f) ∈ N u
      rcases hs with h | h
      · rw [ite_eq_left h, memN, ← h]
        exact he
      · have hne : L f ≠ u := fun hh => (f.property.ne) (hh.trans h.symm)
        rw [ite_eq_right hne, memN, ← h, hsym (R f) (L f)]
        exact he
    · intro e he f hf h
      obtain ⟨_, he⟩ := (memI u e).mp he
      obtain ⟨_, hf⟩ := (memI u f).mp hf
      change (if L e = u then R e else L e) = (if L f = u then R f else L f) at h
      have el (he : R e = u) : L e ≠ u := fun hh => e.property.ne (hh.trans he.symm)
      have fl (hf : R f = u) : L f ≠ u := fun hh => f.property.ne (hh.trans hf.symm)
      rcases he with he | he <;> rcases hf with hf | hf
      · rw [ite_eq_left he, ite_eq_left hf] at h
        exact byEnds e f (he.trans hf.symm) h
      · rw [ite_eq_left he, ite_eq_right (fl hf)] at h
        have hr : R f = L e := hf.trans he.symm
        exact False.elim (e.property.not_ge (h.le.trans (f.property.le.trans hr.le)))
      · rw [ite_eq_right (el he), ite_eq_left hf] at h
        have hl : L f = R e := hf.trans he.symm
        exact False.elim (f.property.not_ge (h.symm.le.trans (e.property.le.trans hl.symm.le)))
      · rw [ite_eq_right (el he), ite_eq_right (fl hf)] at h
        exact byEnds e f h (he.trans hf.symm)
  have cardJ (w a : Fin n) (h : adj a w = true) : (J w a).card ≤ Δ - 1 := by
    have hne : a ≠ w := fun hh => by simp [hh, hloop] at h
    have has : ∃ e ∈ I w, ends a e := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨⟨(a,w), hlt⟩, (memI _ _).mpr ⟨h, Or.inr rfl⟩, Or.inl rfl⟩
      · exact ⟨⟨(w,a), hlt⟩, (memI _ _).mpr ⟨(hsym _ _).trans h, Or.inl rfl⟩, Or.inr rfl⟩
    obtain ⟨e, he, ha⟩ := has
    have hsub : J w a ⊆ (I w).erase e := by
      intro f hf
      obtain ⟨hf, hfa⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_erase.mpr ⟨fun hh => hfa (hh.symm ▸ ha), hf⟩
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_erase_of_mem he).trans_le (Nat.sub_le_sub_right (cardI w) 1))
  have cardAround (a b : Fin n) (h : adj a b = true) : (around a b).card ≤ (Δ - 1) * (Δ - 1) := by
    have hcard : ((N a).erase b).card ≤ Δ - 1 :=
      (Finset.card_erase_of_mem ((memN a b).mpr h)).trans_le (Nat.sub_le_sub_right (hdeg a) 1)
    exact (Finset.card_biUnion_le_card_mul _ _ _ (fun w hw =>
      cardJ w a ((memN a w).mp (Finset.mem_erase.mp hw).2))).trans
        (Nat.mul_le_mul_right _ hcard)
  have via (f : E) (hf : live f) (a b w : Fin n) (ha : ¬ ends a f) (hb : ¬ ends b f)
      (h : adj a w = true) (hw : ends w f) : f ∈ around a b := by
    refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_erase.mpr
      ⟨fun he => hb (he ▸ hw), (memN a w).mpr h⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨(memI _ _).mpr ⟨hf, hw⟩, ha⟩
  have hbad (e : E) : (bad e).card < (5 * Δ ^ 2) / 4 := by
    by_cases h : live e
    · let u := L e
      let v := R e
      have hu : e ∈ I u := (memI _ _).mpr ⟨h, Or.inl rfl⟩
      have hv : e ∈ I v := (memI _ _).mpr ⟨h, Or.inr rfl⟩
      have hsub : bad e ⊆ ((I u).erase e ∪ (I v).erase e) ∪ (around u v ∪ around v u) := by
        intro f hf
        obtain ⟨hne, _, hfl, hc⟩ := (Finset.mem_filter.mp hf).2
        by_cases hfu : ends u f
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨hne.symm, (memI _ _).mpr ⟨hfl, hfu⟩⟩))
        by_cases hfv : ends v f
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨hne.symm, (memI _ _).mpr ⟨hfl, hfv⟩⟩))
        apply Finset.mem_union_right
        rcases hc with huL | huR | hvL | hvR | huL | huR | hvL | hvR
        · exact (hfu (Or.inl huL.symm)).elim
        · exact (hfu (Or.inr huR.symm)).elim
        · exact (hfv (Or.inl hvL.symm)).elim
        · exact (hfv (Or.inr hvR.symm)).elim
        · exact Finset.mem_union_left _ (via f hfl u v (L f) hfu hfv huL (Or.inl rfl))
        · exact Finset.mem_union_left _ (via f hfl u v (R f) hfu hfv huR (Or.inr rfl))
        · exact Finset.mem_union_right _ (via f hfl v u (L f) hfv hfu hvL (Or.inl rfl))
        · exact Finset.mem_union_right _ (via f hfl v u (R f) hfv hfu hvR (Or.inr rfl))
      have hiu : ((I u).erase e).card ≤ Δ - 1 :=
        (Finset.card_erase_of_mem hu).trans_le (Nat.sub_le_sub_right (cardI u) 1)
      have hiv : ((I v).erase e).card ≤ Δ - 1 :=
        (Finset.card_erase_of_mem hv).trans_le (Nat.sub_le_sub_right (cardI v) 1)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h₁ := (Finset.card_union_le ((I u).erase e) ((I v).erase e)).trans
        (Nat.add_le_add hiu hiv)
      have h₂ := (Finset.card_union_le (around u v) (around v u)).trans
        (Nat.add_le_add (cardAround u v h) (cardAround v u ((hsym _ _).trans h)))
      have hend := hc.trans (Nat.add_le_add h₁ h₂)
      have hcases : Δ = 1 ∨ Δ = 2 := by omega
      rcases hcases with rfl | rfl <;> omega
    · have he : bad e = ∅ := by
        ext f
        simp [bad, h]
      rw [he, Finset.card_empty]
      have hcases : Δ = 1 ∨ Δ = 2 := by omega
      rcases hcases with rfl | rfl <;> decide
  have hbays (e f : E) (h : f ∈ bad e) : e ∈ bad f := by
    obtain ⟨hn, he, hf, hc⟩ := (Finset.mem_filter.mp h).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.symm, hf, he, ?_⟩
    unfold Specs.IsStrongEdgeConflict at hc ⊢
    grind
  have hirr (e : E) : e ∉ bad e := by simp [bad]
  obtain ⟨c, hc⟩ := color_avoiding_neighbors bad hbays hbad hirr Finset.univ
  exact ⟨c, fun e f hn he hf h => hc e (Finset.mem_univ _) f (Finset.mem_univ _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, he, hf, h⟩)⟩

end ErdosNesetrilStrongDag.DeltaOneAndTwoStrongEdgeEliminator
