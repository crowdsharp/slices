import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-geom-perelman-scalar-ode-blowup/ -/



/-!
# 3D Ricci Flow Scalar-Curvature ODE Lower Comparison (∂_t R ≥ ΔR + (2/3) R²)
CrowdSharp Stage 0 structural lemma `lemma-geom-perelman-scalar-ode-blowup` feeding `summit-ricci-flow-minimal-surfaces-3manifold-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-geom-perelman-scalar-ode-blowup`. -/
def lemma_statement : Prop :=
  ∀ R₁ R₂ R₃ : ℝ, R₁ ^ 2 + R₂ ^ 2 + R₃ ^ 2 ≥ (R₁ + R₂ + R₃) ^ 2 / 3

theorem target_lemma : lemma_statement := by
  intro a b c
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
  nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
