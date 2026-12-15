import BooleanSensitivityDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring

namespace BooleanSensitivityDag.MobiusFourierAdapter
open BooleanSensitivityDag.Specs

private theorem invert {α : Type*} [DecidableEq α] (f : Finset α → ℤ) (U : Finset α) :
    (∑ S ∈ U.powerset, (-1 : ℤ) ^ (U.card - S.card) * (∑ T ∈ S.powerset, f T)) = f U := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a U ha ih =>
    rw [Finset.sum_powerset_insert ha]
    let w (S : Finset α) : ℤ := (-1 : ℤ) ^ (U.card - S.card)
    let L (g : Finset α → ℤ) (S : Finset α) := w S * (∑ T ∈ S.powerset, g T)
    let g (S : Finset α) := f (insert a S)
    have hleft :
        (∑ S ∈ U.powerset, (-1 : ℤ) ^ ((insert a U).card - S.card) *
          (∑ T ∈ S.powerset, f T)) = -(∑ S ∈ U.powerset, L f S) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro S hS
      have hcard := Finset.card_le_card (Finset.mem_powerset.mp hS)
      rw [Finset.card_insert_of_notMem ha,
        show U.card + 1 - S.card = (U.card - S.card) + 1 by omega, pow_succ]
      simp [L, w]
    have hright :
        (∑ S ∈ U.powerset, (-1 : ℤ) ^ ((insert a U).card - (insert a S).card) *
          (∑ T ∈ (insert a S).powerset, f T)) =
          (∑ S ∈ U.powerset, L f S) + (∑ S ∈ U.powerset, L g S) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro S hS
      have has : a ∉ S := fun h => ha ((Finset.mem_powerset.mp hS) h)
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem has,
        Nat.add_sub_add_right, Finset.sum_powerset_insert has]
      simp only [L, w, g, mul_add]
    rw [hleft, hright, neg_add_cancel_left]
    exact ih g

theorem mobius_fourier_adapter_ok : MobiusFourierAdapterSpec := by
  constructor
  · intro n f
    unfold zeroSensitivity
    congr 1
    ext i
    simp
  · intro n f U
    exact (invert f U).symm

#print axioms mobius_fourier_adapter_ok
end BooleanSensitivityDag.MobiusFourierAdapter
