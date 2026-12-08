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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lu/b103-lucas-exact-23/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Lucas Number L_{23} = F_{22} + F_{24} ≥ C (Exact 64079) (Exact 23-th Lucas number via Nat.fib). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.fib (23 - 1) + Nat.fib (23 + 1)) : ℕ) : ℝ)

theorem target_bound : target_pred (64078) := by
  dsimp only [target_pred]
  have hf22 : Nat.fib 22 = 17711 := by rfl
  have hf24 : Nat.fib 24 = 46368 := by rfl
  norm_num [hf22, hf24,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
