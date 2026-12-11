import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Universal Motzkin Upper Bound:
    `M_n ≤ C · 3^n` for all `n` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ,
    ((∑ k ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * k) * (Nat.choose (2 * k) k / (k + 1)) : ℕ) : ℝ) ≤
      C * (3 : ℝ) ^ n

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1 : ℝ) := by
  intro n
  let s := Finset.range (n/2+1)
  let f (i : ℕ) := Nat.choose n i * 2^i
  have hS : s.image (fun k => 2*k) ⊆ Finset.range (n+1) := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    have hk' : k < n/2+1 := Finset.mem_range.mp hk
    exact Finset.mem_range.mpr (by omega)
  have hsum : (∑ k ∈ s, Nat.choose n (2*k) * (Nat.choose (2*k) k / (k+1))) ≤ 3^n := by
    calc
      _ ≤ ∑ k ∈ s, f (2*k) := by
        apply Finset.sum_le_sum
        intro k hk
        exact Nat.mul_le_mul_left _ ((Nat.div_le_self _ _).trans (Nat.choose_le_two_pow _ _))
      _ = ∑ i ∈ s.image (fun k => 2*k), f i := by
        symm
        apply Finset.sum_image
        intro a ha b hb h
        change 2*a = 2*b at h
        omega
      _ ≤ ∑ i ∈ Finset.range (n+1), f i := Finset.sum_le_sum_of_subset hS
      _ = _ := by
        simpa [f, Nat.mul_comm] using (add_pow (2:ℕ) 1 n).symm
  simpa only [one_mul, Nat.cast_pow, Nat.cast_ofNat] using
    (show ((∑ k ∈ s, Nat.choose n (2*k) * (Nat.choose (2*k) k / (k+1)) : ℕ) : ℝ) ≤
      ((3^n:ℕ):ℝ) by exact_mod_cast hsum)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
