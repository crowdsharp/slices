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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lu/b103-lucas-exact-11/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Lucas Number L_{11} = F_{10} + F_{12} ≥ C (Exact 199) (Exact 11-th Lucas number via Nat.fib). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.fib (11 - 1) + Nat.fib (11 + 1)) : ℕ) : ℝ)

theorem target_bound : target_pred (199) := by
  dsimp only [target_pred]
  have hf10 : Nat.fib 10 = 55 := by rfl
  have hf12 : Nat.fib 12 = 144 := by rfl
  norm_num [hf10, hf12,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
