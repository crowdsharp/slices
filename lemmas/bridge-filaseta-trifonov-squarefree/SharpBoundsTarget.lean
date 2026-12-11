/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-filaseta-trifonov-squarefree/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Exact third-order forward difference identity Δ³ f(k) = f(k+3) - 3f(k+2) + 3f(k+1) - f(k). -/
def bridge_third_difference_spec : Prop :=
  ∀ (f : ℕ → ℝ) (k : ℕ),
    ((f (k + 3) - f (k + 2)) - (f (k + 2) - f (k + 1))) -
    ((f (k + 2) - f (k + 1)) - (f (k + 1) - f k)) =
      f (k + 3) - 3 * f (k + 2) + 3 * f (k + 1) - f k

theorem target_lemma : bridge_third_difference_spec := by
  intro f k
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
