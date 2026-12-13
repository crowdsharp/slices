import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-opt-conjugate-gradient-chebyshev-sqrt-kappa-contraction`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-opt-conjugate-gradient-chebyshev-sqrt-kappa-contraction/ (exclude .lake/) -/



/-!
# Conjugate Gradient Krylov Contraction Factor (2 ((√κ − 1)/(√κ + 1))^k: At κ = 4 Gives Contraction Base (2−1)/(2+1) = 1/3 vs. Steepest Descent (4−1)/(4+1) = 3/5!)
CrowdSharp Stage 0 structural lemma `lemma-opt-conjugate-gradient-chebyshev-sqrt-kappa-contraction` feeding `summit-hilbert-conditioning-krylov`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-opt-conjugate-gradient-chebyshev-sqrt-kappa-contraction`. -/
def lemma_statement : Prop :=
  (((2 : ℝ) - 1) / (2 + 1) = (1 : ℝ) / 3) ∧ (((4 : ℝ) - 1) / (4 + 1) = (3 : ℝ) / 5) ∧ ((1 : ℝ) / 3 < (3 : ℝ) / 5)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
