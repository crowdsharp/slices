import BrocardPrimeSquaresDag.Specs
import Mathlib.Tactic.NormNum.Prime

namespace BrocardPrimeSquaresDag.SmallOddPrimes3To7BrocardShard

theorem brocard_p3_to_7_ok : Specs.SmallOddPrimes3To7BrocardShardSpec := by
  intro p q h h₇
  obtain ⟨hp,hq,hp₃,hpq,hconsecutive⟩ := h
  have hpodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hqodd := hq.eq_two_or_odd.resolve_left (by omega)
  have upper (r : ℕ) (hr : Nat.Prime r) (hpr : p < r) : q ≤ r := by
    by_contra! h
    exact hconsecutive r hpr h hr
  rcases (show p = 3 ∨ p = 5 ∨ p = 7 by omega) with rfl | rfl | rfl
  · have hupper := upper 5 (by norm_num) (by decide)
    have he : q = 5 := by omega
    subst q
    let t : Finset ℕ := {11,13,17,19}
    have ht : t.card = 4 := by decide
    rw [← ht]
    apply Finset.card_le_card
    intro r hr
    simp only [t,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num [Finset.mem_filter,Finset.mem_Ioo]
  · have hupper := upper 7 (by norm_num) (by decide)
    have he : q = 7 := by omega
    subst q
    let t : Finset ℕ := {29,31,37,41}
    have ht : t.card = 4 := by decide
    rw [← ht]
    apply Finset.card_le_card
    intro r hr
    simp only [t,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num [Finset.mem_filter,Finset.mem_Ioo]
  · have hupper := upper 11 (by norm_num) (by decide)
    have hq9 : q ≠ 9 := fun h => (by norm_num : ¬ Nat.Prime 9) (h ▸ hq)
    have he : q = 11 := by omega
    subst q
    let t : Finset ℕ := {53,59,61,67}
    have ht : t.card = 4 := by decide
    rw [← ht]
    apply Finset.card_le_card
    intro r hr
    simp only [t,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num [Finset.mem_filter,Finset.mem_Ioo]

#print axioms brocard_p3_to_7_ok
end BrocardPrimeSquaresDag.SmallOddPrimes3To7BrocardShard
