module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fi/b103-fib-exact-26/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Fibonacci Number F_{26} ≥ C (Exact 121393) (Exact 26-th Fibonacci number via Mathlib's Nat.fib). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Nat.fib 26 : ℕ) : ℝ)

theorem target_bound : target_pred (121392) := by
  dsimp only [target_pred]
  have hf26 : Nat.fib 26 = 121393 := by rfl
  norm_num [hf26,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
