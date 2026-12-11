module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/me/b130-mertens-prod-97/ (exclude .lake/) -/


namespace SharpBounds

/-- Mertens Euler Sieve Product ∏_{p≤97} (1 - 1/p) ≤ C (≈ 0.1203) (Exact Mertens sieve density through p ≤ 97). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∏ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 97), (1 - (1 : ℝ) / (p : ℝ)) ≤ C

theorem target_bound : target_pred (301 / 2500) := by
  unfold target_pred
  have hp : Finset.filter Nat.Prime (Finset.Icc 1 97) = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) := by decide
  rw [hp]
  norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
