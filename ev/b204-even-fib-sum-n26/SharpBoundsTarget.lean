module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ev/b204-even-fib-sum-n26/ (exclude .lake/) -/


namespace SharpBounds

/-- Even-Index Fibonacci Sum ∑_{k≤26} F_{2k} (n = 26). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 26, Nat.fib (2 * k) : ℕ) : ℝ)

theorem target_bound : target_pred (53316291172) := by
  unfold target_pred
  have h2 : Nat.fib 2 = 1 := by rfl
  have h4 : Nat.fib 4 = 3 := by rfl
  have h6 : Nat.fib 6 = 8 := by rfl
  have h8 : Nat.fib 8 = 21 := by rfl
  have h10 : Nat.fib 10 = 55 := by rfl
  have h12 : Nat.fib 12 = 144 := by rfl
  have h14 : Nat.fib 14 = 377 := by rfl
  have h16 : Nat.fib 16 = 987 := by rfl
  have h18 : Nat.fib 18 = 2584 := by rfl
  have h20 : Nat.fib 20 = 6765 := by rfl
  have h22 : Nat.fib 22 = 17711 := by rfl
  have h24 : Nat.fib 24 = 46368 := by rfl
  have h26 : Nat.fib 26 = 121393 := by rfl
  have h28 : Nat.fib 28 = 317811 := by rfl
  have h30 : Nat.fib 30 = 832040 := by rfl
  have h32 : Nat.fib 32 = 2178309 := by rfl
  have h34 : Nat.fib 34 = 5702887 := by rfl
  have h36 : Nat.fib 36 = 14930352 := by rfl
  have h38 : Nat.fib 38 = 39088169 := by rfl
  have h40 : Nat.fib 40 = 102334155 := by rfl
  have h42 : Nat.fib 42 = 267914296 := by rfl
  have h44 : Nat.fib 44 = 701408733 := by rfl
  have h46 : Nat.fib 46 = 1836311903 := by rfl
  have h48 : Nat.fib 48 = 4807526976 := by rfl
  have h50 : Nat.fib 50 = 12586269025 := by rfl
  have h52 : Nat.fib 52 = 32951280099 := by rfl
  rw [show Finset.Icc (1:ℕ) 26 = Finset.Ico 1 27 by decide,
    Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, h2, h4, h6, h8, h10, h12, h14, h16, h18, h20, h22, h24, h26, h28, h30, h32, h34, h36, h38, h40, h42, h44, h46, h48, h50, h52]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
