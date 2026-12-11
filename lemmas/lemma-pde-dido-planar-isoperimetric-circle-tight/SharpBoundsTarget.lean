import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pde-dido-planar-isoperimetric-circle-tight`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pde-dido-planar-isoperimetric-circle-tight/ (exclude .lake/) -/



/-!
# Dido Planar Isoperimetric Circle Equality ((2π R)² = 4π · (π R²) ⇒ L² / (4π A) = 1 on Disks)
CrowdSharp Stage 0 structural lemma `lemma-pde-dido-planar-isoperimetric-circle-tight` feeding `summit-variations-dido-quantum-ns`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-pde-dido-planar-isoperimetric-circle-tight`. -/
def lemma_statement : Prop :=
  ∀ p R : ℝ, 0 < p → 0 < R → (2 * p * R) ^ 2 / (4 * p * (p * R ^ 2)) = 1

theorem target_lemma : lemma_statement := by
  intro p R hp hR
  field_simp [hp.ne', hR.ne']
  <;> ring

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
