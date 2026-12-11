import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-mphys-heat-kernel-chapman-kolmogorov-variance-additivity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-mphys-heat-kernel-chapman-kolmogorov-variance-additivity/ (exclude .lake/) -/



/-!
# Gaussian Heat-Kernel Semigroup Variance Additivity (4π t₁ + 4π t₂ = 4π(t₁ + t₂) Under Convolution G_{t₁} * G_{t₂} = G_{t₁+t₂})
CrowdSharp Stage 0 structural lemma `lemma-mphys-heat-kernel-chapman-kolmogorov-variance-additivity` feeding `summit-heat-wave-laplace-cfl`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-mphys-heat-kernel-chapman-kolmogorov-variance-additivity`. -/
def lemma_statement : Prop :=
  ∀ p t1 t2 : ℝ, 0 < t1 → 0 < t2 → 4 * p * t1 + 4 * p * t2 = 4 * p * (t1 + t2)

theorem target_lemma : lemma_statement := by
  intro p t1 t2 hp hq
  ring

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
