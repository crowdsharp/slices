import KaplanskyGroupRingDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finsupp.Defs

namespace KaplanskyGroupRingDag.UniqueProductGroupZeroDivisorEliminator

open KaplanskyGroupRingDag.Specs

theorem nonzero_of_unique_product {G : Type} [Group G] {α β : G →₀ ℚ} {a b : G}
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

theorem unique_prod_kaplansky_ok : UniqueProductGroupZeroDivisorEliminatorSpec := by
  intro G _ h α β hα hβ
  obtain ⟨a, ha, b, hb, hn⟩ := h α.support β.support
    (Finsupp.support_nonempty_iff.mpr hα) (Finsupp.support_nonempty_iff.mpr hβ)
  exact ⟨a * b, nonzero_of_unique_product ha hb hn⟩

#print axioms unique_prod_kaplansky_ok

end KaplanskyGroupRingDag.UniqueProductGroupZeroDivisorEliminator
