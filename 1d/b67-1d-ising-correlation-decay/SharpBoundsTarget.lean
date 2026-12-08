module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/1d/b67-1d-ising-correlation-decay/ (exclude .lake/) -/


namespace SharpBounds

/-- 1D Ising correlation factor bound `|Real.tanh x| ≤ C` for all `x : ℝ` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x : ℝ, |Real.tanh x| ≤ C

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num,?_⟩
  intro x
  exact abs_le.mpr ⟨(Real.neg_one_lt_tanh x).le,(Real.tanh_lt_one x).le⟩

end SharpBounds

#print axioms SharpBounds.target_bound
