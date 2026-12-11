module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fi/b53-fib-lame-gcd-bound/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Lamé's Fibonacci Growth Lower Bound:
    for all `k ≥ 1`, `C · ((1 + √5)/2)^(k - 1) ≤ (Nat.fib (k + 1) : ℝ)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    C * ((1 + Real.sqrt 5) / 2) ^ (k - 1) ≤ (Nat.fib (k + 1) : ℝ)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  change 1 * Real.goldenRatio ^ j ≤ (Nat.fib (j + 2) : ℝ)
  rw [one_mul, ← Real.fib_succ_sub_goldenConj_mul_fib, Nat.fib_add_two, Nat.cast_add]
  have hm := mul_le_mul_of_nonneg_right
    (show -Real.goldenConj ≤ (1 : ℝ) by linarith [Real.neg_one_lt_goldenConj])
    (Nat.cast_nonneg (Nat.fib j) : (0 : ℝ) ≤ (Nat.fib j : ℝ))
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
