/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lem_b63_fenchel_young_exp_core/ -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Exponential Conjugate Core: x y ≤ x log x - x + e^y -/
noncomputable def lem_b63_fenchel_young_exp_core_spec : Prop :=
  ∀ x y : ℝ, 0 < x → x * y ≤ x * Real.log x - x + Real.exp y

theorem target_lemma : lem_b63_fenchel_young_exp_core_spec := by
  intro x y hx
  have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos y) hx)
  rw [Real.log_div (Real.exp_ne_zero y) hx.ne', Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hx.le
  have heq : x * (Real.exp y / x) = Real.exp y := by
    field_simp
  nlinarith only [hmul, heq]

#print axioms target_lemma

end CrowdSharp.Lemmas
