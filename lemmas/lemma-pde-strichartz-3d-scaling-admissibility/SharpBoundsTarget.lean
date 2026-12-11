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
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pde-strichartz-3d-scaling-admissibility/ -/



/-!
# 3D Schrödinger Symmetric Strichartz Scaling Identity (2/p + 3/p = 3/2 ⇔ p = 10/3)
CrowdSharp Stage 0 structural lemma `lemma-pde-strichartz-3d-scaling-admissibility` feeding `summit-nonlinear-pdes-dispersive-optimal-transport-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-pde-strichartz-3d-scaling-admissibility`. -/
def lemma_statement : Prop :=
  ((2 : ℝ) / ((10 : ℝ) / 3) + 3 / ((10 : ℝ) / 3) = (3 : ℝ) / 2) ∧ (((3 : ℝ) + 2) / (3 - 2) = 5)

theorem target_lemma : lemma_statement := by
  constructor <;> norm_num

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
