import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-opt-hypercube-isotropic-constant-exact-1-12`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-opt-hypercube-isotropic-constant-exact-1-12/ (exclude .lake/) -/



/-!
# Unit Hypercube [−1/2, 1/2]^n Exact Isotropic Variance (∫_{-1/2}^{1/2} x² dx = 1/12 ⇒ L_{[−1/2,1/2]^n}² = 1/12, Dimension-Free!)
CrowdSharp Stage 0 structural lemma `lemma-opt-hypercube-isotropic-constant-exact-1-12` feeding `summit-w8-klartag-lehec-bourgain-slicing`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-opt-hypercube-isotropic-constant-exact-1-12`. -/
def lemma_statement : Prop :=
  ((((1 : ℝ) / 2) ^ 3 - (-(1 : ℝ) / 2) ^ 3) / 3 = (1 : ℝ) / 12) ∧ ((0 : ℝ) < 1 / 12)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
