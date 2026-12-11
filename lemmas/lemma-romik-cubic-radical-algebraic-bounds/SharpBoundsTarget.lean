/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_romik_cubic_radical_algebraic_bounds/ -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Romik Ambidextrous Sofa Cubic Radical Identity (u = ∛(3 + 2√2) + ∛(3 − 2√2) Satisfies u³ − 3u − 6 = 0, u ∈ (2.35, 2.36)) (`lemma-romik-cubic-radical-algebraic-bounds`): Because (3 + 2√2)(3 − 2√2) = 1, setting a = (3 + 2√2)^{1/3} > 0 gives u = a + a⁻¹ with u³ − 3u = a³ + a⁻³ = 6, pinning u ∈ (47/20, 59/25) = (2.35, 2.36)! -/
def lemma_romik_cubic_radical_algebraic_bounds_spec : Prop :=
  ((3 + 2 * Real.sqrt 2) * (3 - 2 * Real.sqrt 2) = 1) ∧
  (∀ a : ℝ, a ≠ 0 → ((a + 1 / a) ^ 3) - 3 * (a + 1 / a) = (a ^ 3) + (1 / (a ^ 3))) ∧
  (((47 / 20 : ℝ) ^ 3) - 3 * (47 / 20 : ℝ) < 6) ∧
  (6 < ((59 / 25 : ℝ) ^ 3) - 3 * (59 / 25 : ℝ))

theorem target_lemma : lemma_romik_cubic_radical_algebraic_bounds_spec := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · intro a ha
    field_simp
    ring

#print axioms target_lemma

end CrowdSharp.Lemmas
