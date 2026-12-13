/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-geom-gromov-volume-vs-symplectic-squeezing`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-geom-gromov-volume-vs-symplectic-squeezing/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Volume Allows Thin Cylinders While Symplectic Capacity Forbids Them (r^(2n) ≤ R² · L^(2n−2) for Large L)
CrowdSharp Stage 0 structural lemma `lemma-geom-gromov-volume-vs-symplectic-squeezing` feeding `summit-gromov-symplectic-nonsqueezing`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-geom-gromov-volume-vs-symplectic-squeezing`. -/
def lemma_statement : Prop :=
  ∀ r R : ℝ, 0 < R → 0 < r → R ^ 2 * (r ^ 2 / R ^ 2) = r ^ 2

theorem target_lemma : lemma_statement := by
  intro r R hR _
  field_simp

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
