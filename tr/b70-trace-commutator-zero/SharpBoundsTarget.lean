module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/tr/b70-trace-commutator-zero/ (exclude .lake/) -/


namespace SharpBounds

/-- Trace of any 2×2 matrix commutator vanishes: `|Matrix.trace (A * B - B * A)| ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, |Matrix.trace (A * B - B * A)| ≤ C

theorem target_bound : target_pred (0) := by
  unfold target_pred
  intro A B
  simp only [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self, abs_zero, le_refl]

end SharpBounds

#print axioms SharpBounds.target_bound
