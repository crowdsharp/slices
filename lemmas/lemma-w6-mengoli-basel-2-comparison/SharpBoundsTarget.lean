/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_mengoli_basel_2_comparison_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_mengoli_basel_2_comparison_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-mengoli-basel-2-comparison`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-mengoli-basel-2-comparison/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Basel Term Comparison (k ≥ 2 ⟹ 1/k² ≤ 1/((k − 1) k)) (`lemma-w6-mengoli-basel-2-comparison`):
    Certifies the termwise bound proving ∑_{k=1}^n 1/k² < 2 directly from Mengoli's telescoping sum. -/
def lemma_w6_mengoli_basel_2_comparison_spec : Prop :=
  ∀ k : ℕ, 2 ≤ k → (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / (((k : ℝ) - 1) * (k : ℝ))



theorem target_lemma : lemma_w6_mengoli_basel_2_comparison_spec  := by
  intro k hk
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hp' : (0:ℝ) < (k:ℝ)-1 := by linarith
  exact one_div_le_one_div_of_le (mul_pos hp' hp) (by nlinarith only [hp])

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
