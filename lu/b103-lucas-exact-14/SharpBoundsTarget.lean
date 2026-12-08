module

public import Mathlib.Algebra.BigOperators.Fin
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lu/b103-lucas-exact-14/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Lucas Number L_{14} = F_{13} + F_{15} ≥ C (Exact 843) (Exact 14-th Lucas number via Nat.fib). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.fib (14 - 1) + Nat.fib (14 + 1)) : ℕ) : ℝ)

theorem target_bound : target_pred (842) := by
  dsimp only [target_pred]
  have hf13 : Nat.fib 13 = 233 := by rfl
  have hf15 : Nat.fib 15 = 610 := by rfl
  norm_num [hf13, hf15,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
