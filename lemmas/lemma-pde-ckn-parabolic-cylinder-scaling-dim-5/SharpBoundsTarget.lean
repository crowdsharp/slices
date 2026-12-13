/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pde-ckn-parabolic-cylinder-scaling-dim-5`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pde-ckn-parabolic-cylinder-scaling-dim-5/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# 3D Navier–Stokes Parabolic Space-Time Cylinder Scaling Vol_𝒫(Q_r) = r³ · r² = r⁵ (So ∫_{Q_r} |∇u|² Scales as r⁻¹!)
CrowdSharp Stage 0 structural lemma `lemma-pde-ckn-parabolic-cylinder-scaling-dim-5` feeding `summit-w8-caffarelli-kohn-nirenberg-partial`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-pde-ckn-parabolic-cylinder-scaling-dim-5`. -/
def lemma_statement : Prop :=
  ∀ r : ℝ, 0 < r → (r ^ 3 * r ^ 2) / r ^ 4 = r

theorem target_lemma : lemma_statement := by
  intro r hr
  field_simp
  <;> ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
