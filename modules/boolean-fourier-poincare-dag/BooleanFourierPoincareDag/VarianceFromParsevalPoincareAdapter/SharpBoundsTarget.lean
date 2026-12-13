import BooleanFourierPoincareDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped Classical

namespace BooleanFourierPoincareDag.VarianceFromParsevalPoincareAdapter


theorem variance_poincare_ok : BooleanFourierPoincareDag.Specs.VarianceFromParsevalPoincareAdapterSpec := by
  classical
  intro n f fhat mean var hp
  let N : ℝ := (2 : ℝ)^n
  have hN : N ≠ 0 := pow_ne_zero _ (by norm_num)
  have hc : (Fintype.card (Fin n → Bool) : ℝ) = N := by simp [N, Fintype.card_bool]
  have hzero : fhat ∅ = mean := by simp [fhat, mean]
  have hx (x : Fin n → Bool) : (f x - mean)^2 =
      f x^2 - (2 * mean) * f x + mean^2 := by ring
  have hv : var = (1/N) * (∑ x, f x^2) - mean^2 := by
    simp only [var, hx, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hc]
    change (1/N) * ((∑ x, f x^2) - (2 * mean) * (∑ x, f x) + N * mean^2) =
      (1/N) * (∑ x, f x^2) - mean^2
    rw [show mean = (1/N) * (∑ x, f x) from rfl]
    field_simp; ring
  let nonemptySets := (Finset.univ : Finset (Finset (Fin n))).erase ∅
  have hsum := Finset.sum_erase_add (s := Finset.univ)
    (f := fun S => (fhat S)^2) (Finset.mem_univ ∅)
  rw [hzero] at hsum
  have he : var = ∑ S ∈ nonemptySets, (fhat S)^2 := by
    change var = ∑ S ∈ (Finset.univ.erase ∅), (fhat S)^2
    change (∑ S, (fhat S)^2) = (1/N) * (∑ x, f x^2) at hp
    rw [hv, ← hp]
    exact (eq_sub_of_add_eq hsum).symm
  rw [he]
  calc
    _ ≤ ∑ S ∈ nonemptySets, (S.card : ℝ) * (fhat S)^2 := by
      apply Finset.sum_le_sum
      intro S hS
      have hk : (1 : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hk (sq_nonneg (fhat S))
    _ = _ := by
      have h := Finset.sum_erase_add (s := Finset.univ)
        (f := fun S => (S.card : ℝ) * (fhat S)^2) (Finset.mem_univ ∅)
      simpa only [nonemptySets, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero] using h

end BooleanFourierPoincareDag.VarianceFromParsevalPoincareAdapter
