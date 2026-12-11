/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma_shoelace_triangle_area/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Shoelace Formula & Translation Invariance of Triangle Area -/
noncomputable def lemma_shoelace_triangle_area_spec : Prop :=
  ∀ (P Q R T : ℝ × ℝ),
    ((Q.1 + T.1) - (P.1 + T.1)) * ((R.2 + T.2) - (P.2 + T.2)) -
    ((R.1 + T.1) - (P.1 + T.1)) * ((Q.2 + T.2) - (P.2 + T.2)) =
    (Q.1 - P.1) * (R.2 - P.2) - (R.1 - P.1) * (Q.2 - P.2)

theorem target_lemma : lemma_shoelace_triangle_area_spec := by
  intro P Q R T
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
