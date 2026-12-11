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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lu/b204-lucas-sum-n2/ (exclude .lake/) -/


namespace SharpBounds

/-- Cumulative Lucas Sum ∑_{k≤2} L_k (n = 2). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 2, (Nat.fib (k - 1) + Nat.fib (k + 1)) : ℕ) : ℝ)

theorem target_bound : target_pred (4) := by
  unfold target_pred
  have h0 : Nat.fib 0 = 0 := by rfl
  have h1 : Nat.fib 1 = 1 := by rfl
  have h2 : Nat.fib 2 = 1 := by rfl
  have h3 : Nat.fib 3 = 2 := by rfl
  rw [show Finset.Icc (1:ℕ) 2 = Finset.Ico 1 3 by decide,
    Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
