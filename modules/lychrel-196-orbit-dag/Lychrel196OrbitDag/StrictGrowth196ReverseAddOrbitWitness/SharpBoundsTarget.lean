import Lychrel196OrbitDag.Specs
import Mathlib.Data.Nat.Digits.Lemmas

open scoped Classical

namespace Lychrel196OrbitDag.StrictGrowth196ReverseAddOrbitWitness

private theorem reversePositive (m : ℕ) (hm : 0 < m) :
    0 < Nat.ofDigits 10 (Nat.digits 10 m).reverse := by
  by_contra! h
  have hn : m ≠ 0 := hm.ne'
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hmem : (Nat.digits 10 m).getLast hne ∈ (Nat.digits 10 m).reverse :=
    List.mem_reverse.mpr (List.getLast_mem hne)
  exact Nat.getLast_digit_ne_zero 10 hn
    (Nat.digits_zero_of_eq_zero (by decide) (Nat.eq_zero_of_le_zero h) _ hmem)

theorem strict_growth_196_orbit_ok : Lychrel196OrbitDag.Specs.StrictGrowth196ReverseAddOrbitWitnessSpec := by
  intro k
  have horbit : ∀ j, 0 < (Lychrel196OrbitDag.Specs.revAdd10^[j]) 196 := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact Nat.lt_of_lt_of_le ih (Nat.le_add_right ..)
  rw [Function.iterate_succ_apply']
  exact Nat.lt_add_of_pos_right (reversePositive _ (horbit k))

end Lychrel196OrbitDag.StrictGrowth196ReverseAddOrbitWitness
