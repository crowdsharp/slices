module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b71-cauchy-integral-estimate-ml/ (exclude .lake/) -/


namespace SharpBounds

/-- Cauchy ML-inequality scalar core: `‖w‖ ≤ M ∧ 0 ≤ L → ‖w‖ * L ≤ C * (M * L)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (w : ℂ) (M L : ℝ), ‖w‖ ≤ M → 0 ≤ L → ‖w‖ * L ≤ C * (M * L)

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro w M L hw hL
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hw hL

end SharpBounds

#print axioms SharpBounds.target_bound
