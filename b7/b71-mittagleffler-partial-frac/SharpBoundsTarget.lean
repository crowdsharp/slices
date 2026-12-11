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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mi/b71-mittagleffler-partial-frac/ (exclude .lake/) -/


namespace SharpBounds

/-- Meromorphic partial fraction identity for `1 / (z^2 - 1)` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ z : ℂ, z ≠ 1 → z ≠ -1 →
    ‖1 / (z ^ 2 - 1) - (1 / 2 : ℂ) * (1 / (z - 1) - 1 / (z + 1))‖ ≤ C

theorem target_bound : target_pred (0) := by
  intro z h₁ h₂
  have ha : z-1 ≠ 0 := sub_ne_zero.mpr h₁
  have hb : z+1 ≠ 0 := by intro he; apply h₂; linear_combination he
  have hc : z^2-1 ≠ 0 := by
    rw [show z^2-1=(z-1)*(z+1) by ring]
    exact mul_ne_zero ha hb
  have h : 1/(z^2-1) - (1/2:ℂ)*(1/(z-1)-1/(z+1)) = 0 := by
    field_simp [ha,hb,hc]
    <;> ring
  rw [h,norm_zero]

end SharpBounds

#print axioms SharpBounds.target_bound
