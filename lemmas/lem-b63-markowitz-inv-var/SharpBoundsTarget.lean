/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lem_b63_markowitz_inv_var/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Markowitz Inverse-Variance Weight Identity -/
noncomputable def lem_b63_markowitz_inv_var_spec : Prop :=
  ∀ v1 v2 : ℝ, 0 < v1 → 0 < v2 →
    (v2 / (v1 + v2)) ^ 2 * v1 + (v1 / (v1 + v2)) ^ 2 * v2 = v1 * v2 / (v1 + v2)

theorem target_lemma : lem_b63_markowitz_inv_var_spec := by
  intro v1 v2 h1 h2
  have hsum : v1 + v2 ≠ 0 := (add_pos h1 h2).ne'
  field_simp
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
