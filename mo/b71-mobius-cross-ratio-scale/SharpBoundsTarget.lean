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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mo/b71-mobius-cross-ratio-scale/ (exclude .lake/) -/


namespace SharpBounds

/-- Scaling invariance of the complex 4-point cross-ratio (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ z1 z2 z3 z4 lam : ℂ, lam ≠ 0 → z1 ≠ z4 → z2 ≠ z3 →
    ‖((z1 - z3) * (z2 - z4)) / ((z1 - z4) * (z2 - z3)) -
     ((lam*z1 - lam*z3) * (lam*z2 - lam*z4)) / ((lam*z1 - lam*z4) * (lam*z2 - lam*z3))‖ ≤ C

theorem target_bound : target_pred (0) := by
  intro z₁ z₂ z₃ z₄ a ha _ _
  have h (x y : ℂ) : a*x-a*y = a*(x-y) := by ring
  simp only [h]
  have he (x y : ℂ) : (a*x)*(a*y) = (a*a)*(x*y) := by ring
  simp only [he,mul_div_mul_left _ _ (mul_ne_zero ha ha),sub_self,norm_zero,le_refl]

end SharpBounds

#print axioms SharpBounds.target_bound
