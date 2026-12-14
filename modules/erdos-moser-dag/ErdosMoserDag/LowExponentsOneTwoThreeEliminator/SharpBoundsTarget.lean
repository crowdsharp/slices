import ErdosMoserDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic

open scoped Classical

namespace ErdosMoserDag.LowExponentsOneTwoThreeEliminator


private def sums (n k : ℕ) : ℤ := ∑ j ∈ Finset.Icc 1 n, (j : ℤ) ^ k

private lemma sums_succ (n k : ℕ) : sums (n+1) k = sums n k + ((n : ℤ)+1)^k := by
  have hi : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold sums
  rw [hi, Finset.sum_insert (by simp), Nat.cast_add, Nat.cast_one, add_comm]

private lemma sums_one (n : ℕ) : 2 * sums n 1 = (n : ℤ) * (n+1) := by
  induction n with
  | zero => simp [sums]
  | succ n ih =>
    rw [sums_succ, Nat.cast_succ]
    nlinarith only [ih]

private lemma sums_two (n : ℕ) : 6 * sums n 2 = (n : ℤ) * (n+1) * (2*n+1) := by
  induction n with
  | zero => simp [sums]
  | succ n ih =>
    rw [sums_succ]
    push_cast
    nlinarith only [ih]

private lemma sums_three (n : ℕ) : 4 * sums n 3 = ((n : ℤ) * (n+1))^2 := by
  induction n with
  | zero => simp [sums]
  | succ n ih =>
    rw [sums_succ]
    push_cast
    nlinarith only [ih]

theorem low_exponents_123_ok : ErdosMoserDag.Specs.LowExponentsOneTwoThreeEliminatorSpec := by

  intro m k hm hk hkl h
  change (∑ j ∈ Finset.Icc 1 (m-1), j ^ k) = m ^ k at h
  have he : sums (m-1) k = (m : ℤ) ^ k := by
    unfold sums
    simpa only [Nat.cast_sum, Nat.cast_pow] using congrArg (fun x : ℕ => (x : ℤ)) h
  have hm1 : 1 ≤ m := by omega
  have hmZ : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hmn : (m : ℤ) ≠ 0 := by omega
  interval_cases k
  · have hh := sums_one (m-1)
    rw [he, Int.natCast_sub hm1, Nat.cast_one] at hh
    have hh' : (m : ℤ) * ((m : ℤ) - 3) = 0 := by nlinarith only [hh]
    have hp := (mul_eq_zero.mp hh').resolve_left hmn
    exact ⟨by exact_mod_cast (show (m : ℤ) = 3 by omega), rfl⟩
  · have hh := sums_two (m-1)
    rw [he, Int.natCast_sub hm1, Nat.cast_one] at hh
    have hh' : (m : ℤ) * (2 * (m : ℤ)^2 - 9 * (m : ℤ) + 1) = 0 := by
      nlinarith only [hh]
    have hp := (mul_eq_zero.mp hh').resolve_left hmn
    exfalso
    by_cases h5 : 5 ≤ m
    · have h5Z : (5 : ℤ) ≤ (m : ℤ) := by exact_mod_cast h5
      have hMul : 0 ≤ (m : ℤ) * (2 * (m : ℤ) - 9) := mul_nonneg (by omega) (by omega)
      nlinarith only [hp, hMul]
    · interval_cases m <;> norm_num at hp
  · have hh := sums_three (m-1)
    rw [he, Int.natCast_sub hm1, Nat.cast_one] at hh
    have hh' : (m : ℤ)^2 * ((m : ℤ)^2 - 6 * (m : ℤ) + 1) = 0 := by
      nlinarith only [hh]
    have hp := (mul_eq_zero.mp hh').resolve_left (pow_ne_zero _ hmn)
    exfalso
    by_cases h6 : 6 ≤ m
    · have h6Z : (6 : ℤ) ≤ (m : ℤ) := by exact_mod_cast h6
      have hMul : 0 ≤ (m : ℤ) * ((m : ℤ) - 6) := mul_nonneg (by omega) (by omega)
      nlinarith only [hp, hMul]
    · interval_cases m <;> norm_num at hp


end ErdosMoserDag.LowExponentsOneTwoThreeEliminator
