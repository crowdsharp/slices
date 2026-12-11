module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fi/b57-fib-sum-squares/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Fibonacci Sum-of-Squares Identity:
    `∑_{k=0}^n F_k² ≤ C · F_n · F_{n+1}` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, ((∑ k ∈ Finset.range (n + 1), (Nat.fib k) ^ 2 : ℕ) : ℝ) ≤
    C * ((Nat.fib n * Nat.fib (n + 1) : ℕ) : ℝ)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n
  have h : (∑ k ∈ Finset.range (n + 1), (Nat.fib k) ^ 2 : ℕ) = Nat.fib n * Nat.fib (n + 1) := by
    induction n with
    | zero => norm_num [Finset.sum_range_succ, Finset.sum_range_zero]
    | succ n ih =>
      change (∑ k ∈ Finset.range (n + 2), (Nat.fib k) ^ 2 : ℕ) = Nat.fib (n + 1) * Nat.fib (n + 2)
      rw [Finset.sum_range_succ, ih, Nat.fib_add_two (n := n)]
      ring
  simp only [h, one_mul, le_refl]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
