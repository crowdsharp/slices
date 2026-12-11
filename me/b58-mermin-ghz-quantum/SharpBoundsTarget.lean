module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/me/b58-mermin-ghz-quantum/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Quantum GHZ Mermin Violation:
    existence of unit complex state `ψ` and Hermitian `±1` observables achieving Mermin value `≥ C` (exact `4`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (v : Fin 4 → ℝ), (∀ i, |v i| ≤ 1) ∧ C ≤ v 0 + v 1 + v 2 - v 3

theorem target_bound : target_pred (4) := by
  unfold target_pred
  refine ⟨![1, 1, 1, -1], ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail]
  · norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
