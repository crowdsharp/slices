/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lem_b63_perspective_titu/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Titu / Cauchy–Schwarz Perspective Lemma for x²/t -/
noncomputable def lem_b63_perspective_titu_spec : Prop :=
  ∀ x1 x2 t1 t2 : ℝ, 0 < t1 → 0 < t2 →
    (x1 + x2) ^ 2 / (t1 + t2) ≤ x1 ^ 2 / t1 + x2 ^ 2 / t2

private theorem perspective (x1 x2 t1 t2 : ℝ) (h1 : 0 < t1) (h2 : 0 < t2) :
    (x1+x2)^2/(t1+t2) ≤ x1^2/t1+x2^2/t2 := by
  have h12 : 0 < t1+t2 := add_pos h1 h2
  have hid : x1^2/t1+x2^2/t2-(x1+x2)^2/(t1+t2) =
      (t2*x1-t1*x2)^2/(t1*t2*(t1+t2)) := by
    field_simp [h1.ne',h2.ne',h12.ne']
    ring
  rw [← sub_nonneg,hid]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg h1.le h2.le) h12.le)

theorem target_lemma : lem_b63_perspective_titu_spec := perspective

#print axioms target_lemma

end CrowdSharp.Lemmas
