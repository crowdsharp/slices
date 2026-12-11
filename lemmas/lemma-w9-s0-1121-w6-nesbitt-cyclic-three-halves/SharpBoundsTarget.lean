/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1121_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1121_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1121-w6-nesbitt-cyclic-three-halves`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1121-w6-nesbitt-cyclic-three-halves/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1121-w6-nesbitt-cyclic-three-halves`) feeding `summit-w6-nesbitt-cyclic-three-halves` (Nesbitt's Inequality (a/(b+c) + b/(c+a) + c/(a+b) ≥ 3/2 for All Positive Reals a, b, c)):
    Weighted Hilbert–Sobolev Parallelogram & Energy Splitting Lemma (Weights (12, 13)) -/
def w9_s0_1121_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (((12 : ℝ) * u i + (13 : ℝ) * v i) ^ 2 + ((12 : ℝ) * u i - (13 : ℝ) * v i) ^ 2)) =
      2 * (∑ i : Fin d, ((144 : ℝ) * (u i) ^ 2 + (169 : ℝ) * (v i) ^ 2))

theorem target_lemma : w9_s0_1121_spec := by
  intro n u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
