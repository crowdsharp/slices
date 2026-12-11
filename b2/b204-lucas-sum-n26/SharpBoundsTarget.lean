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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lu/b204-lucas-sum-n26/ (exclude .lake/) -/


namespace SharpBounds

/-- Cumulative Lucas Sum ∑_{k≤26} L_k (n = 26). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 26, (Nat.fib (k - 1) + Nat.fib (k + 1)) : ℕ) : ℝ)

theorem target_bound : target_pred (710644) := by
  unfold target_pred
  have h0 : Nat.fib 0 = 0 := by rfl
  have h1 : Nat.fib 1 = 1 := by rfl
  have h2 : Nat.fib 2 = 1 := by rfl
  have h3 : Nat.fib 3 = 2 := by rfl
  have h4 : Nat.fib 4 = 3 := by rfl
  have h5 : Nat.fib 5 = 5 := by rfl
  have h6 : Nat.fib 6 = 8 := by rfl
  have h7 : Nat.fib 7 = 13 := by rfl
  have h8 : Nat.fib 8 = 21 := by rfl
  have h9 : Nat.fib 9 = 34 := by rfl
  have h10 : Nat.fib 10 = 55 := by rfl
  have h11 : Nat.fib 11 = 89 := by rfl
  have h12 : Nat.fib 12 = 144 := by rfl
  have h13 : Nat.fib 13 = 233 := by rfl
  have h14 : Nat.fib 14 = 377 := by rfl
  have h15 : Nat.fib 15 = 610 := by rfl
  have h16 : Nat.fib 16 = 987 := by rfl
  have h17 : Nat.fib 17 = 1597 := by rfl
  have h18 : Nat.fib 18 = 2584 := by rfl
  have h19 : Nat.fib 19 = 4181 := by rfl
  have h20 : Nat.fib 20 = 6765 := by rfl
  have h21 : Nat.fib 21 = 10946 := by rfl
  have h22 : Nat.fib 22 = 17711 := by rfl
  have h23 : Nat.fib 23 = 28657 := by rfl
  have h24 : Nat.fib 24 = 46368 := by rfl
  have h25 : Nat.fib 25 = 75025 := by rfl
  have h26 : Nat.fib 26 = 121393 := by rfl
  have h27 : Nat.fib 27 = 196418 := by rfl
  rw [show Finset.Icc (1:ℕ) 26 = Finset.Ico 1 27 by decide,
    Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
