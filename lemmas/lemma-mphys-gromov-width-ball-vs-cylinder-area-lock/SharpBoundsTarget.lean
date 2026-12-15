/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-mphys-gromov-width-ball-vs-cylinder-area-lock`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-mphys-gromov-width-ball-vs-cylinder-area-lock/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Gromov Symplectic Capacity Monotonicity (c_G(B^{2n}(R)) = π R² ≤ c_G(B²(r) × ℝ^{2n−2}) = π r² Forces R ≤ r Whenever R, r > 0!)
CrowdSharp Stage 0 structural lemma `lemma-mphys-gromov-width-ball-vs-cylinder-area-lock` feeding `summit-w8-gromov-nonsqueezing-symplectic`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-mphys-gromov-width-ball-vs-cylinder-area-lock`. -/
def lemma_statement : Prop :=
  ∀ pi_v R r : ℝ, 0 < pi_v → 0 < R → 0 < r → pi_v * R ^ 2 ≤ pi_v * r ^ 2 → R ≤ r

theorem target_lemma : lemma_statement := by
  intro pi_v R r hp hR hr h
  by_contra! hlt
  have hprod := mul_pos (sub_pos.mpr hlt) (add_pos hR hr)
  have hsq : 0 < R ^ 2 - r ^ 2 := by nlinarith only [hprod]
  have hweighted := mul_pos hp hsq
  nlinarith only [h, hweighted]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
