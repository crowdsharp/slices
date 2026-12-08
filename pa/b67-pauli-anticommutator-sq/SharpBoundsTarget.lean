module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pa/b67-pauli-anticommutator-sq/ (exclude .lake/) -/


namespace SharpBounds

/-- Clifford / Dirac anticommutator square identity on 2×2 real matrices (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B + B * A = 0 →
    ∀ i j : Fin 2, |((A + B) * (A + B) - (A * A + B * B)) i j| ≤ C

theorem target_bound : target_pred (0) := by
  intro A B h i j
  have he : (A+B)*(A+B)-(A*A+B*B) = A*B+B*A := by noncomm_ring
  simp only [he,h,Matrix.zero_apply,abs_zero,le_rfl]

end SharpBounds

#print axioms SharpBounds.target_bound
