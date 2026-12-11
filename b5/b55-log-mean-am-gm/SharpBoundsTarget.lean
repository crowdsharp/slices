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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lo/b55-log-mean-am-gm/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Logarithmic-Arithmetic Mean Inequality:
    for `0 < a < b`, `(b - a) / log(b / a) ≤ C · (a + b)` (exact `C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → (b - a) / Real.log (b / a) ≤ C * (a + b)

theorem target_bound : target_pred (1 / 2) := by
  unfold target_pred
  intro a b ha hab
  let t := (b-a)/(b+a)
  have hb := ha.trans hab
  have hden : 0 < b+a := add_pos hb ha
  have ht : 0 < t := div_pos (sub_pos.mpr hab) hden
  have ht1 : t < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  have ht2 : 1-t ≠ 0 := (sub_pos.mpr ht1).ne'
  have he : (1+t)/(1-t) = b/a := by
    dsimp only [t] at ht2 ⊢
    field_simp [ht2, hden.ne', ha.ne'] <;> ring
  have hl := Real.sum_range_le_log_div ht.le ht1 1
  rw [he] at hl
  norm_num [Finset.sum_range_one] at hl
  have hx : 0 < Real.log (b/a) := by linarith only [hl, ht]
  apply (div_le_iff₀ hx).mpr
  have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ (1/2 : ℝ)*(a+b) by positivity)
  have hr : (1/2 : ℝ)*(a+b)*(2*t) = b-a := by
    dsimp only [t]
    field_simp [hden.ne'] <;> ring
  linarith only [hm,hr]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
