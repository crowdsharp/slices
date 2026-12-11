import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.FieldSimp

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-mphys-einstein-velocity-addition-subluminal-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-mphys-einstein-velocity-addition-subluminal-identity/ (exclude .lake/) -/



/-!
# Einstein Relativistic Velocity Addition Exact Subluminal Factorization (1 − ((u + v)/(1 + uv))² = (1 − u²)(1 − v²) / (1 + uv)² > 0 Whenever |u|, |v| < 1!)
CrowdSharp Stage 0 structural lemma `lemma-mphys-einstein-velocity-addition-subluminal-identity` feeding `summit-special-relativity-minkowski`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-mphys-einstein-velocity-addition-subluminal-identity`. -/
def lemma_statement : Prop :=
  ∀ u v : ℝ, -1 < u → u < 1 → -1 < v → v < 1 → 1 - ((u + v) / (1 + u * v)) ^ 2 = ((1 - u ^ 2) * (1 - v ^ 2)) / (1 + u * v) ^ 2 ∧ 0 < 1 + u * v

theorem target_lemma : lemma_statement := by
  intro u v hu₀ hu₁ hv₀ hv₁
  have hu : |u| < 1 := abs_lt.mpr ⟨hu₀,hu₁⟩
  have hv : |v| < 1 := abs_lt.mpr ⟨hv₀,hv₁⟩
  have huv : |u*v| < 1 := by
    rw [abs_mul]
    nlinarith only [hu, mul_nonneg (abs_nonneg u) (sub_nonneg.mpr hv.le)]
  have hd : 0 < 1+u*v := by linarith only [(abs_lt.mp huv).1]
  refine ⟨?_,hd⟩
  field_simp [hd.ne']
  ring

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
