import KaplanskyGroupRingDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Basic

namespace KaplanskyGroupRingDag.SingletonSupportMonomialEliminator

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

theorem singleton_supp_kaplansky_ok : SingletonSupportMonomialEliminatorSpec := by
  classical
  intro G _ α β hs hα hβ
  rcases hs with hαone | hβone
  · obtain ⟨a, hs⟩ := Finset.card_eq_one.mp hαone
    have ha : a ∈ α.support := hs.symm ▸ Finset.mem_singleton_self a
    obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.mpr hβ
    refine ⟨a * b, nonzero_of_unique_product ha hb ?_⟩
    intro x hx y _ hxy
    have he : x = a := by simpa [hs] using hx
    subst x
    exact ⟨rfl, mul_left_cancel hxy⟩
  · obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hα
    obtain ⟨b, hs⟩ := Finset.card_eq_one.mp hβone
    have hb : b ∈ β.support := hs.symm ▸ Finset.mem_singleton_self b
    refine ⟨a * b, nonzero_of_unique_product ha hb ?_⟩
    intro x _ y hy hxy
    have he : y = b := by simpa [hs] using hy
    subst y
    exact ⟨mul_right_cancel hxy, rfl⟩

#print axioms singleton_supp_kaplansky_ok

end KaplanskyGroupRingDag.SingletonSupportMonomialEliminator
