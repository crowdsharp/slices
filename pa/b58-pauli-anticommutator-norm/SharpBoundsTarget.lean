module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pa/b58-pauli-anticommutator-norm/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Pauli Hamiltonian Eigenvalue Bound:
    `|(z |a|² + (x - i y) ā b + (x + i y) b̄ a - z |b|²)| ≤ C · √(x²+y²+z²)` for `‖a‖²+‖b‖²=1` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x y z a b : ℝ, a ^ 2 + b ^ 2 = 1 →
    |z * (a ^ 2 - b ^ 2) + 2 * x * a * b| ≤ C * Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro x y z a b hab
  rw [one_mul]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have hunit : (a ^ 2 - b ^ 2) ^ 2 + (2 * a * b) ^ 2 = 1 := by
    calc
      _ = (a ^ 2 + b ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hab] <;> norm_num
  have hc : (z * (a ^ 2 - b ^ 2) + 2 * x * a * b) ^ 2 ≤
      (x ^ 2 + z ^ 2) * ((a ^ 2 - b ^ 2) ^ 2 + (2 * a * b) ^ 2) := by
    nlinarith only [sq_nonneg (x * (a ^ 2 - b ^ 2) - z * (2 * a * b))]
  rw [hunit, mul_one] at hc
  nlinarith only [hc, sq_nonneg y]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
