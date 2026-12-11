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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b66-cauchy-schwarz-lattice-svp/ (exclude .lake/) -/


namespace SharpBounds

/-- `L¹ ≤ 2 * L²` norm bound in `ℝ⁴` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ v1 v2 v3 v4 : ℝ,
    |v1| + |v2| + |v3| + |v4| ≤ C * Real.sqrt (v1^2 + v2^2 + v3^2 + v4^2)

theorem target_bound : target_pred (2) := by
  refine ⟨by norm_num, ?_⟩
  intro a b c d
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith only [sq_abs a,sq_abs b,sq_abs c,sq_abs d,
    sq_nonneg (|a|-|b|),sq_nonneg (|a|-|c|),sq_nonneg (|a|-|d|),
    sq_nonneg (|b|-|c|),sq_nonneg (|b|-|d|),sq_nonneg (|c|-|d|)]

end SharpBounds

#print axioms SharpBounds.target_bound
