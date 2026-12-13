import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-opt-fenchel-biconjugate-quadratic-scaling-reciprocity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-opt-fenchel-biconjugate-quadratic-scaling-reciprocity/ (exclude .lake/) -/



/-!
# Fenchel–Legendre Conjugate Reciprocity ((α/2 x²)* = (1/(2α)) y² Satisfies α · (1/α) = 1 and Young Inequality (α/2)x² + (1/(2α))y² ≥ xy)
CrowdSharp Stage 0 structural lemma `lemma-opt-fenchel-biconjugate-quadratic-scaling-reciprocity` feeding `summit-duality-proximal-foundations`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-opt-fenchel-biconjugate-quadratic-scaling-reciprocity`. -/
def lemma_statement : Prop :=
  ∀ a x y : ℝ, 0 < a → x * y ≤ (a / 2) * x ^ 2 + (1 / (2 * a)) * y ^ 2

theorem target_lemma : lemma_statement := by
  intro a x y ha
  have hpos : 0 < 2 * a := by positivity
  have hclear : (2 * a) * ((a / 2) * x ^ 2 + (1 / (2 * a)) * y ^ 2) =
      (a * x) ^ 2 + y ^ 2 := by
    field_simp [ha.ne'] <;> ring
  apply (mul_le_mul_iff_of_pos_left hpos).mp
  rw [hclear]
  nlinarith only [sq_nonneg (a * x - y)]

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
