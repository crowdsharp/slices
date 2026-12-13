import PteIdealPowersDag.Specs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace PteIdealPowersDag.AffineShiftScalePteInvarianceAdapter

private theorem sumAffine {n : ℕ} (a : Fin n → ℤ) (m t : ℤ) (k : ℕ) :
    (∑ i : Fin n, (m * a i + t) ^ k) =
      ∑ j ∈ Finset.range (k + 1),
        (∑ i : Fin n, a i ^ j) * (m ^ j * t ^ (k - j) * (k.choose j : ℤ)) := by
  calc
    _ = ∑ i : Fin n, ∑ j ∈ Finset.range (k + 1),
        a i ^ j * (m ^ j * t ^ (k - j) * (k.choose j : ℤ)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow]
      ring
    _ = ∑ j ∈ Finset.range (k + 1), ∑ i : Fin n,
        a i ^ j * (m ^ j * t ^ (k - j) * (k.choose j : ℤ)) := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_mul]

theorem affine_scale_shift_pte_ok : PteIdealPowersDag.Specs.AffineShiftScalePteInvarianceAdapterSpec := by
  intro n a b m t _ hm hsol
  have hsum (j : ℕ) (hj : j < n) : (∑ i : Fin n, a i ^ j) = ∑ i : Fin n, b i ^ j := by
    by_cases h0 : j = 0
    · subst j
      simp
    · exact hsol.2 j (by omega) hj
  refine ⟨?_, ?_⟩
  · intro he
    change (∑ i : Fin n, (m * a i + t)^n) = ∑ i : Fin n, (m * b i + t)^n at he
    have hlow :
        (∑ j ∈ Finset.range n, (∑ i : Fin n, a i ^ j) * (m ^ j * t ^ (n - j) * (n.choose j : ℤ))) =
        ∑ j ∈ Finset.range n, (∑ i : Fin n, b i ^ j) * (m ^ j * t ^ (n - j) * (n.choose j : ℤ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hsum j (Finset.mem_range.mp hj)]
    rw [sumAffine, sumAffine, Finset.sum_range_succ, Finset.sum_range_succ, hlow] at he
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one] at he
    exact hsol.1 (mul_right_cancel₀ (pow_ne_zero n hm) (add_left_cancel he))
  · intro k _ hk
    change (∑ i : Fin n, (m * a i + t)^k) = ∑ i : Fin n, (m * b i + t)^k
    rw [sumAffine, sumAffine]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsum j (by have h := Finset.mem_range.mp hj; omega)]

end PteIdealPowersDag.AffineShiftScalePteInvarianceAdapter
