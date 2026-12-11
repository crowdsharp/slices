module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/b60-bennett-phi-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Bennett's function lower bound: `(1 + u) * log (1 + u) - u ≥ C * u^2 / (1 + u / 3)` for all `u ≥ 0` (`C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ u : ℝ, 0 ≤ u →
    C * u ^ 2 / (1 + u / 3) ≤ (1 + u) * Real.log (1 + u) - u

theorem target_bound : target_pred (1 / 2) := by
  unfold target_pred
  intro u hu
  let x := u / (u + 2)
  have hden : 0 < u + 2 := by positivity
  have hx : 0 ≤ x := div_nonneg hu hden.le
  have hxt : x < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  have he : (1+x)/(1-x) = 1+u := by
    dsimp only [x]
    field_simp [hden.ne', show 1 - u/(u+2) ≠ 0 by exact (sub_pos.mpr hxt).ne']
    ring
  have hlog := Real.sum_range_le_log_div hx hxt 2
  rw [he] at hlog
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hlog
  have hl : 2 * (x + x^3 / 3) ≤ Real.log (1+u) := by linarith only [hlog]
  have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+u by linarith)
  have hrat : (1+u)*(2 * (x + x^3 / 3)) - u - ((1/2)*u^2/(1+u/3)) = (u^3*(u^2+4*u))/(6*(u+2)^3*(u+3)) := by
    dsimp only [x]
    field_simp [hden.ne', show u+3 ≠ 0 by positivity, show 1+u/3 ≠ 0 by positivity,
      show 2+u ≠ 0 by positivity]
    ring
  have hb : 0 ≤ ((u^3*(u^2+4*u))/(6*(u+2)^3*(u+3)) : ℝ) := by positivity
  nlinarith only [hm,hrat,hb]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
