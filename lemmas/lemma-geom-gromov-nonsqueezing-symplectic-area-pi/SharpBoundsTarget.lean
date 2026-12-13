/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-geom-gromov-nonsqueezing-symplectic-area-pi`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-geom-gromov-nonsqueezing-symplectic-area-pi/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Gromov Non-Squeezing Symplectic Capacity Monotonicity (π r² ≤ π R² ⇔ r ≤ R for r, R > 0)
CrowdSharp Stage 0 structural lemma `lemma-geom-gromov-nonsqueezing-symplectic-area-pi` feeding `summit-gromov-symplectic-nonsqueezing`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-geom-gromov-nonsqueezing-symplectic-area-pi`. -/
def lemma_statement : Prop :=
  ∀ p r R : ℝ, 0 < p → 0 < r → 0 < R → (p * r ^ 2 ≤ p * R ^ 2 ↔ r ≤ R)

theorem target_lemma : lemma_statement := by
  intro p r R hp hr hR
  rw [mul_le_mul_iff_right₀ hp]
  exact (sq_le_sq₀ hr.le hR.le)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
