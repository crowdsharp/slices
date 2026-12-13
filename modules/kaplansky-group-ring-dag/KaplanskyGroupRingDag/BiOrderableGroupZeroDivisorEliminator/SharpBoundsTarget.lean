import KaplanskyGroupRingDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace KaplanskyGroupRingDag.BiOrderableGroupZeroDivisorEliminator

open KaplanskyGroupRingDag.Specs

private theorem nonzero_of_unique_product {G : Type} [Group G] {α β : G →₀ ℚ} {a b : G}
    (ha : a ∈ α.support) (hb : b ∈ β.support)
    (unique : ∀ x ∈ α.support, ∀ y ∈ β.support, x * y = a * b → x = a ∧ y = b) :
    qGroupRingMul α β (a * b) ≠ 0 := by
  classical
  unfold qGroupRingMul
  rw [Finset.sum_eq_single_of_mem a ha]
  · rw [Finset.sum_eq_single_of_mem b hb]
    · simp only [if_pos rfl]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
    · intro y hy hne
      exact if_neg (fun h => hne (unique a ha y hy h).2)
  · intro x hx hne
    apply Finset.sum_eq_zero
    intro y hy
    exact if_neg (fun h => hne (unique x hx y hy h).1)

private theorem unique_prod_kaplansky_ok : UniqueProductGroupZeroDivisorEliminatorSpec := by
  intro G _ h α β hα hβ
  obtain ⟨a, ha, b, hb, hn⟩ := h α.support β.support
    (Finsupp.support_nonempty_iff.mpr hα) (Finsupp.support_nonempty_iff.mpr hβ)
  exact ⟨a * b, nonzero_of_unique_product ha hb hn⟩

private theorem exists_least {G : Type} {r : G → G → Prop}
    (total : ∀ a b, a ≠ b → r a b ∨ r b a)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (s : Finset G) (hs : s.Nonempty) : ∃ a ∈ s, ∀ x ∈ s, a = x ∨ r a x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert x s hx ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨a, ha, hleast⟩ := ih hn
      rcases total x a (fun h => hx (h.symm ▸ ha)) with hxa | hax
      · refine ⟨x, Finset.mem_insert_self _ _, ?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Or.inl rfl
        · rcases hleast y hy with rfl | hay
          · exact Or.inr hxa
          · exact Or.inr (trans _ _ _ hxa hay)
      · refine ⟨a, Finset.mem_insert_of_mem ha, ?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Or.inr hax
        · exact hleast y hy
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      subst s
      refine ⟨x, by simp, ?_⟩
      intro y hy
      have hyx : y = x := by simpa using hy
      exact Or.inl hyx.symm

theorem biorderable_kaplansky_ok : BiOrderableGroupZeroDivisorEliminatorSpec := by
  intro G _ lt irrefl trans total invariant
  apply unique_prod_kaplansky_ok G
  intro A B hA hB
  obtain ⟨a, ha, hminA⟩ := exists_least total trans A hA
  obtain ⟨b, hb, hminB⟩ := exists_least total trans B hB
  refine ⟨a, ha, b, hb, ?_⟩
  intro x hx y hy hxy
  rcases hminA x hx with rfl | hax <;> rcases hminB y hy with rfl | hby
  · exact ⟨rfl, rfl⟩
  · exact False.elim (irrefl _ (hxy ▸ (invariant _ _ a hby).1))
  · exact False.elim (irrefl _ (hxy ▸ (invariant _ _ b hax).2))
  · have h := trans _ _ _ (invariant _ _ b hax).2 (invariant _ _ x hby).1
    exact False.elim (irrefl _ (hxy ▸ h))

#print axioms biorderable_kaplansky_ok

end KaplanskyGroupRingDag.BiOrderableGroupZeroDivisorEliminator
