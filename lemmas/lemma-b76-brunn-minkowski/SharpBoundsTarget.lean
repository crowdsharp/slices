/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b76_brunn_minkowski_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b76_brunn_minkowski_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b76-brunn-minkowski`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b76-brunn-minkowski/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Brunn–Minkowski Volumetric Concavity Inequality: Implies the sharp isoperimetric inequality in every dimension. -/
noncomputable def lemma_b76_brunn_minkowski_spec : Prop :=
  ∀ (a₁ a₂ b₁ b₂ : ℝ), 0 < a₁ → 0 < a₂ → 0 < b₁ → 0 < b₂ → Real.sqrt ((a₁ + b₁) * (a₂ + b₂)) ≥ Real.sqrt (a₁ * a₂) + Real.sqrt (b₁ * b₂)

theorem target_lemma : lemma_b76_brunn_minkowski_spec := by
  intro a c b d ha hc hb hd
  have hac := Real.sq_sqrt (by positivity : 0 ≤ a*c)
  have hbd := Real.sq_sqrt (by positivity : 0 ≤ b*d)
  have had := Real.sq_sqrt (by positivity : 0 ≤ a*d)
  have hbc := Real.sq_sqrt (by positivity : 0 ≤ b*c)
  have hcross : Real.sqrt (a*c)*Real.sqrt (b*d) = Real.sqrt (a*d)*Real.sqrt (b*c) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ a*c), ← Real.sqrt_mul (by positivity : 0 ≤ a*d)]
    congr 1
    ring
  apply Real.le_sqrt_of_sq_le
  nlinarith only [hac,hbd,had,hbc,hcross,sq_nonneg (Real.sqrt (a*d)-Real.sqrt (b*c))]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
