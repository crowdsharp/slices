module

public import Mathlib.Algebra.BigOperators.Fin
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ef/b60-efron-stein-two-indep/ (exclude .lake/) -/


namespace SharpBounds

/-- Efron–Stein / Poincaré inequality on `{0, 1}^2`: `Var(f) ≤ C * (1/4) * ((f00-f10)^2 + (f01-f11)^2 + (f00-f01)^2 + (f10-f11)^2)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ f00 f01 f10 f11 : ℝ,
    let μ := (f00 + f01 + f10 + f11) / 4
    let v := ((f00 - μ) ^ 2 + (f01 - μ) ^ 2 + (f10 - μ) ^ 2 + (f11 - μ) ^ 2) / 4
    v ≤ C * (((f00 - f10) ^ 2 + (f01 - f11) ^ 2 + (f00 - f01) ^ 2 + (f10 - f11) ^ 2) / 4)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro a b c d
  dsimp only
  nlinarith only [sq_nonneg (a + b - c - d), sq_nonneg (a - b + c - d), sq_nonneg (a - b - c + d)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
