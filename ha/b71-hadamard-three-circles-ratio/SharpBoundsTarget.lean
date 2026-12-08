module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b71-hadamard-three-circles-ratio/ (exclude .lake/) -/


namespace SharpBounds

/-- Hadamard three-circles geometric-vs-arithmetic bound `√(M1 * M3) ≤ C * ((M1 + M3) / 2)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ M1 M3 : ℝ, 0 ≤ M1 → 0 ≤ M3 → Real.sqrt (M1 * M3) ≤ C * ((M1 + M3) / 2)

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro a b ha hb
  rw [one_mul,Real.sqrt_le_iff]
  exact ⟨by linarith,by nlinarith only [sq_nonneg (a-b)]⟩

end SharpBounds

#print axioms SharpBounds.target_bound
