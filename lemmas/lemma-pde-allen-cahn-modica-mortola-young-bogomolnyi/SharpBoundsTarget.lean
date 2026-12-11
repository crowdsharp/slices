import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pde-allen-cahn-modica-mortola-young-bogomolnyi`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pde-allen-cahn-modica-mortola-young-bogomolnyi/ (exclude .lake/) -/



/-!
# Modica–Mortola / Allen–Cahn Phase-Field Energy Bogomolnyi Lower Bound (ε |∇u|² / 2 + W(u)/(2ε) ≥ √W(u) |∇u|)
CrowdSharp Stage 0 structural lemma `lemma-pde-allen-cahn-modica-mortola-young-bogomolnyi` feeding `summit-variations-dido-quantum-ns`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-pde-allen-cahn-modica-mortola-young-bogomolnyi`. -/
def lemma_statement : Prop :=
  ∀ eps g sw : ℝ, 0 < eps → 0 ≤ g → 0 ≤ sw → sw * g ≤ eps * g ^ 2 / 2 + sw ^ 2 / (2 * eps)

theorem target_lemma : lemma_statement := by
  intro eps g sw heps _ _
  have h : (eps*g^2/2+sw^2/(2*eps)) - (sw*g) = (eps*g - sw)^2/(2*eps) := by
    field_simp [heps.ne']
    <;> ring
  apply sub_nonneg.mp
  rw [h]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) heps.le)

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
