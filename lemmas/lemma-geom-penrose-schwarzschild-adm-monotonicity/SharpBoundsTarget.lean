import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-geom-penrose-schwarzschild-adm-monotonicity/ -/



/-!
# Riemannian Penrose Horizon-Area Monotonicity (A ≤ 16 π m² ⇒ A₁ ≤ A₂ when m₁ = m₂)
CrowdSharp Stage 0 structural lemma `lemma-geom-penrose-schwarzschild-adm-monotonicity` feeding `summit-ricci-flow-minimal-surfaces-3manifold-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-geom-penrose-schwarzschild-adm-monotonicity`. -/
def lemma_statement : Prop :=
  ∀ m a p : ℝ, 0 ≤ m → 0 < p → a ≤ 16 * p * m ^ 2 → (a / (16 * p)) ≤ m ^ 2

theorem target_lemma : lemma_statement := by
  intro m a p _ hp ha
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hp)).mpr
  simpa only [mul_comm (m ^ 2)] using ha

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
