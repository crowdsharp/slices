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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/od/b185-odd-fib-sum-n4/ (exclude .lake/) -/


namespace SharpBounds

/-- Odd-Index Fibonacci Sum ∑_{k≤4} F_{2k-1} (n = 4). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 4, Nat.fib (2 * k - 1) : ℕ) : ℝ)

theorem target_bound : target_pred (21) := by
  unfold target_pred
  have h1 : Nat.fib 1 = 1 := by rfl
  have h3 : Nat.fib 3 = 2 := by rfl
  have h5 : Nat.fib 5 = 5 := by rfl
  have h7 : Nat.fib 7 = 13 := by rfl
  rw [show Finset.Icc (1:ℕ) 4 = Finset.Ico 1 5 by decide,
    Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, h1, h3, h5, h7]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
