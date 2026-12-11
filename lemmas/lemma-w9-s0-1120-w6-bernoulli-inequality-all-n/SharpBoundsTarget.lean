/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1120_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1120_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1120-w6-bernoulli-inequality-all-n`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1120-w6-bernoulli-inequality-all-n/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1120-w6-bernoulli-inequality-all-n`) feeding `summit-w6-bernoulli-inequality-all-n` (Bernoulli's Inequality ((1 + x)^n ≥ 1 + n x for All n ∈ ℕ and x ≥ −1)):
    Weighted Hilbert–Sobolev Parallelogram & Energy Splitting Lemma (Weights (11, 13)) -/
def w9_s0_1120_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (((11 : ℝ) * u i + (13 : ℝ) * v i) ^ 2 + ((11 : ℝ) * u i - (13 : ℝ) * v i) ^ 2)) =
      2 * (∑ i : Fin d, ((121 : ℝ) * (u i) ^ 2 + (169 : ℝ) * (v i) ^ 2))

theorem target_lemma : w9_s0_1120_spec := by
  intro n u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
