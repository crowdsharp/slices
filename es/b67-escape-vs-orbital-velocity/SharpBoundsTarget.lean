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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/es/b67-escape-vs-orbital-velocity/ (exclude .lake/) -/


namespace SharpBounds

/-- Escape-to-orbital velocity ratio `√(2*μ/r) / √(μ/r) ≥ C` for all `μ, r > 0` (`√2 ≈ 1.414213`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ mu r : ℝ, 0 < mu → 0 < r → C ≤ Real.sqrt (2 * mu / r) / Real.sqrt (mu / r)

theorem target_bound : target_pred (1414213 / 1000000) := by
  intro m r hm hr
  rw [mul_div_assoc,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (div_pos hm hr)).ne']
  exact Real.le_sqrt_of_sq_le (by norm_num)

end SharpBounds

#print axioms SharpBounds.target_bound
