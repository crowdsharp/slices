import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Narayana–Catalan Summation Identity:
    for all `n ≥ 1`, `∑_{k=1}^n (1/n) C(n, k) C(n, k-1) ≤ C · C_n` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∑ k ∈ Finset.Icc 1 n, (Nat.choose n k * Nat.choose n (k - 1) : ℝ) / (n : ℝ)) ≤
      C * ((Nat.choose (2 * n) n / (n + 1) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

private theorem narayanaNumerator (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, Nat.choose n k * Nat.choose n (k-1)) =
      Nat.choose (2*n) (n+1) := by
  calc
    _ = ∑ k ∈ Finset.Icc 1 n, Nat.choose n k * Nat.choose n (n+1-k) := by
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hk
      rw [← show n-(k-1) = n+1-k by omega]
      rw [Nat.choose_symm (show k-1 ≤ n by omega)]
    _ = ∑ k ∈ Finset.range (n+1+1), Nat.choose n k * Nat.choose n (n+1-k) := by
      apply Finset.sum_subset
      · intro k hk
        exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
      · intro k hk hki
        have hk' := Finset.mem_range.mp hk
        by_cases h0 : k = 0
        · subst k
          rw [Nat.sub_zero,Nat.choose_eq_zero_of_lt (by omega : n < n+1),mul_zero]
        · have hlast : k = n+1 := by
            by_contra hne
            exact hki (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
          rw [hlast,Nat.choose_eq_zero_of_lt (by omega : n < n+1),zero_mul]
    _ = _ := by
      rw [two_mul,Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem target_bound : target_pred (1 : ℝ) := by
  intro n hn
  rw [one_mul, ← Finset.sum_div]
  have hs :
      (∑ k ∈ Finset.Icc 1 n, (Nat.choose n k:ℝ) * (Nat.choose n (k-1):ℝ)) =
        (Nat.choose (2*n) (n+1):ℝ) := by exact_mod_cast narayanaNumerator n
  rw [hs]
  apply le_of_eq
  have hc := Nat.choose_succ_right_eq (2*n) n
  rw [show 2*n-n=n by omega] at hc
  have hd : (n+1) ∣ Nat.choose (2*n) n := Nat.succ_dvd_centralBinom n
  have he := Nat.div_mul_cancel hd
  have hmul : Nat.choose (2*n) (n+1) = n * (Nat.choose (2*n) n / (n+1)) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < n+1 by omega)
    calc
      _ = Nat.choose (2*n) n*n := hc
      _ = ((Nat.choose (2*n) n/(n+1))*(n+1))*n := by rw [he]
      _ = _ := by ac_rfl
  rw [hmul,Nat.cast_mul,mul_comm,mul_div_cancel_right₀ _ (by exact_mod_cast (show n ≠ 0 by omega))]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
