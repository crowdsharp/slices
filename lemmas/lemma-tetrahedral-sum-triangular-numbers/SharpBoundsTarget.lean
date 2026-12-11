import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Tetrahedral Sum of Triangular Numbers (∑_{k=1}^n k(k + 1)/2 = n(n + 1)(n + 2)/6) (`lemma-tetrahedral-sum-triangular-numbers`): Proves the r = 2 specialization of the Hockey-Stick Identity: the sum of the first n triangular numbers equals the n-th tetrahedral number n(n + 1)(n + 2)/6. -/
def lemma_tetrahedral_sum_triangular_numbers_spec : Prop :=
  ∀ n : ℕ, 2 * (∑ k ∈ Finset.Icc 1 n, Nat.choose (k + 1) 2) = n * (n + 1) * (n + 2) / 3

theorem target_lemma : lemma_tetrahedral_sum_triangular_numbers_spec := by
  have pair (n : ℕ) : 2 * Nat.choose (n+2) 2 = (n+2)*(n+1) := by
    have h := Nat.choose_succ_right_eq (n+2) 1
    simpa only [show 1+1=2 by decide, Nat.choose_one_right,
      show n+2-1=n+1 by omega, Nat.mul_comm] using h
  have aux (n : ℕ) : 3 * (2 * ∑ k ∈ Finset.Icc 1 n, Nat.choose (k+1) 2)
      = n*(n+1)*(n+2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.mul_add, Nat.mul_add, ih, pair]
      ring
  intro n
  have h := congrArg (fun m : ℕ => m/3) (aux n)
  simpa [Nat.mul_comm 3] using h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
