import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pde-otto-villani-gaussian-shift-sharpness/ -/



/-!
# Talagrand–Otto–Villani Shifted Gaussian Exact Equality (W₂² = m² = 2 · (m² / 2) = 2 · KL for All Shifts m)
CrowdSharp Stage 0 structural lemma `lemma-pde-otto-villani-gaussian-shift-sharpness` feeding `summit-nonlinear-pdes-dispersive-optimal-transport-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-pde-otto-villani-gaussian-shift-sharpness`. -/
def lemma_statement : Prop :=
  ∀ m rho : ℝ, 0 < rho → m ^ 2 = (2 / rho) * (rho * m ^ 2 / 2)

theorem target_lemma : lemma_statement := by
  intro m rho hrho
  field_simp [ne_of_gt hrho] <;> ring

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
