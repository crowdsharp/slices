module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b60-coupon-collector-h10/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Coupon Collector expectation at `n = 10`: `10 * ∑_{k=1}^{10} (1/k) ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 10
  C ≤ (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)

theorem target_bound : target_pred (7381 / 252) := by
  unfold target_pred
  dsimp only
  have hi : Finset.Icc 1 (10 : ℕ) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  rw [hi] <;>
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
