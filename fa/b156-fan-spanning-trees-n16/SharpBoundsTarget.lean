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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fa/b156-fan-spanning-trees-n16/ (exclude .lake/) -/


namespace SharpBounds

/-- Fan Graph Spanning Trees τ(F_{1,16}) = F_{32} (fan F_{1,16}). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Nat.fib (2 * 16) : ℕ) : ℝ)

theorem target_bound : target_pred (2178309) := by
  dsimp only [target_pred] <;> (
    have hf32 : Nat.fib 32 = 2178309 := by rfl
    norm_num [hf32,Finset.sum_const,Finset.card_range,nsmul_eq_mul])

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
