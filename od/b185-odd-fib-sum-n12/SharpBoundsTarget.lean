module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/od/b185-odd-fib-sum-n12/ (exclude .lake/) -/


namespace SharpBounds

/-- Odd-Index Fibonacci Sum ∑_{k≤12} F_{2k-1} (n = 12). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 12, Nat.fib (2 * k - 1) : ℕ) : ℝ)

theorem target_bound : target_pred (46368) := by
  unfold target_pred
  have h1 : Nat.fib 1 = 1 := by rfl
  have h3 : Nat.fib 3 = 2 := by rfl
  have h5 : Nat.fib 5 = 5 := by rfl
  have h7 : Nat.fib 7 = 13 := by rfl
  have h9 : Nat.fib 9 = 34 := by rfl
  have h11 : Nat.fib 11 = 89 := by rfl
  have h13 : Nat.fib 13 = 233 := by rfl
  have h15 : Nat.fib 15 = 610 := by rfl
  have h17 : Nat.fib 17 = 1597 := by rfl
  have h19 : Nat.fib 19 = 4181 := by rfl
  have h21 : Nat.fib 21 = 10946 := by rfl
  have h23 : Nat.fib 23 = 28657 := by rfl
  rw [show Finset.Icc (1:ℕ) 12 = Finset.Ico 1 13 by decide,
    Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, h1, h3, h5, h7, h9, h11, h13, h15, h17, h19, h21, h23]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
