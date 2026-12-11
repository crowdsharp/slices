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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lo/b67-lorentz-factor-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Lorentz factor lower bound `1 / √(1 - β^2) ≥ C` for all `|β| < 1` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ β : ℝ, |β| < 1 → C ≤ 1 / Real.sqrt (1 - β ^ 2)

theorem target_bound : target_pred (1) := by
  intro x hx
  have hsq : x^2 < 1 := by
    have habs := pow_lt_pow_left₀ hx (abs_nonneg x) (by decide : 2 ≠ 0)
    simpa only [sq_abs,one_pow] using habs
  have hs := Real.sqrt_pos.mpr (sub_pos.mpr hsq)
  apply (le_div_iff₀ hs).mpr
  rw [one_mul,Real.sqrt_le_iff]
  exact ⟨by norm_num,by nlinarith only [sq_nonneg x]⟩

end SharpBounds

#print axioms SharpBounds.target_bound
