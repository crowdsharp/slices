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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b71-cayley-transform-uhp/ (exclude .lake/) -/


namespace SharpBounds

/-- Cayley transform maps the upper half-plane into the unit disk: `0 < z.im → ‖(z - I)/(z + I)‖ ≤ C` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ z : ℂ, 0 < z.im → ‖(z - Complex.I) / (z + Complex.I)‖ ≤ C

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro z hz
  have h : ‖z - Complex.I‖^2 < ‖z + Complex.I‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re, Complex.sub_re,
      Complex.add_im,Complex.sub_im,Complex.I_re,Complex.I_im,add_zero,sub_zero]
    nlinarith only [hz]
  have hv : ‖z-Complex.I‖ < ‖z+Complex.I‖ := by
    by_contra! h'
    exact (not_le_of_gt h) (pow_le_pow_left₀ (norm_nonneg _) h' 2)
  rw [norm_div]
  exact (div_le_one (lt_of_le_of_lt (norm_nonneg _) hv)).mpr hv.le

end SharpBounds

#print axioms SharpBounds.target_bound
