/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-vinogradov-helfgott-ternary/ -/

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Circle-method positivity bridge: if Re(I_major) > |I_minor|, then Re(I_major + I_minor) > 0. -/
def bridge_circle_closure_spec : Prop :=
  ∀ (I_major I_minor : ℂ),
    ‖I_minor‖ < I_major.re →
    0 < (I_major + I_minor).re

theorem target_lemma : bridge_circle_closure_spec := by
  intro M m h
  have hm : -‖m‖ ≤ m.re := by linarith only [(abs_le.mp (Complex.abs_re_le_norm m)).1]
  rw [Complex.add_re]
  linarith only [h, hm]

#print axioms target_lemma

end CrowdSharp.Lemmas
