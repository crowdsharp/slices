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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lo/b67-lorentz-boost-invariant/ (exclude .lake/) -/


namespace SharpBounds

/-- Minkowski interval invariance under Lorentz boost (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ t x β : ℝ, |β| < 1 →
    let g := 1 / Real.sqrt (1 - β ^ 2)
    |(g * (t - β * x)) ^ 2 - (g * (x - β * t)) ^ 2 - (t ^ 2 - x ^ 2)| ≤ C

theorem target_bound : target_pred (0) := by
  intro t x b hb
  have hsq : b^2 < 1 := by
    have h := pow_lt_pow_left₀ hb (abs_nonneg b) (by decide : 2 ≠ 0)
    simpa only [sq_abs,one_pow] using h
  have hpos := sub_pos.mpr hsq
  simp only [mul_pow,one_div_pow,Real.sq_sqrt hpos.le]
  have h : 1/(1-b^2)*(t-b*x)^2 - 1/(1-b^2)*(x-b*t)^2-(t^2-x^2) = 0 := by
    field_simp [hpos.ne'] <;> ring
  simp only [h,abs_zero,le_rfl]

end SharpBounds

#print axioms SharpBounds.target_bound
