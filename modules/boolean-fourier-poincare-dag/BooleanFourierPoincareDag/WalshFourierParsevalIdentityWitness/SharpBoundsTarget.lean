import BooleanFourierPoincareDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace BooleanFourierPoincareDag.WalshFourierParsevalIdentityWitness

open Finset

theorem walsh_parseval_ok : Specs.WalshFourierParsevalIdentityWitnessSpec := by
  classical
  intro n f
  let X := Fin n → Bool
  let ch (x : X) (i : Fin n) : ℝ := if x i then -1 else 1
  let χ (S : Finset (Fin n)) (x : X) := ∏ i ∈ S, ch x i
  let N : ℝ := 2 ^ n
  have hN : N ≠ 0 := pow_ne_zero _ (by norm_num)
  have hkernel (x y : X) :
      (∑ S : Finset (Fin n), χ S x * χ S y) = if x = y then N else 0 := by
    simp only [χ, ← prod_mul_distrib]
    rw [← powerset_univ, ← prod_one_add]
    by_cases h : x = y
    · subst y
      rw [ite_eq_left rfl]
      calc
        _ = ∏ _ : Fin n, (2 : ℝ) := prod_congr rfl fun i _ => by
          dsimp [ch]
          cases x i <;> norm_num
        _ = _ := by simp [N]
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra! h'
        exact h (funext h')
      apply prod_eq_zero (mem_univ i)
      dsimp [ch]
      cases hx : x i <;> cases hy : y i <;> simp_all
  change (∑ S : Finset (Fin n), (1 / N * ∑ x : X, f x * χ S x) ^ 2) =
    1 / N * ∑ x : X, f x ^ 2
  have hexpand (S : Finset (Fin n)) :
      (1 / N * ∑ x : X, f x * χ S x) ^ 2 =
      1 / N ^ 2 * ∑ x : X, ∑ y : X, (f x * f y) * (χ S x * χ S y) := by
    rw [mul_pow, one_div_pow, pow_two (∑ x : X, f x * χ S x), sum_mul_sum]
    congr 1
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [hexpand, ← mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ x : X,
    (∑ S : Finset (Fin n), ∑ y : X, (f x * f y) * (χ S x * χ S y)) =
        ∑ y : X, (f x * f y) * (∑ S : Finset (Fin n), χ S x * χ S y) by
    intro x
    rw [sum_comm]
    simp only [mul_sum]]
  simp only [hkernel, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [← mul_assoc, ← pow_two, ← sum_mul]
  field_simp

#print axioms walsh_parseval_ok
end BooleanFourierPoincareDag.WalshFourierParsevalIdentityWitness
