/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1220_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1220_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1220-w8-nesbitt-three-variable-inequality`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1220-w8-nesbitt-three-variable-inequality/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1220-w8-nesbitt-three-variable-inequality`) feeding `summit-w8-nesbitt-three-variable-inequality` (Nesbitt's Three-Variable Inequality (a/(b+c) + b/(c+a) + c/(a+b) ≥ 3/2)):
    Weighted Hilbert–Sobolev Parallelogram & Energy Splitting Lemma (Weights (37, 15)) -/
def w9_s0_1220_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (((37 : ℝ) * u i + (15 : ℝ) * v i) ^ 2 + ((37 : ℝ) * u i - (15 : ℝ) * v i) ^ 2)) =
      2 * (∑ i : Fin d, ((1369 : ℝ) * (u i) ^ 2 + (225 : ℝ) * (v i) ^ 2))

theorem target_lemma : w9_s0_1220_spec := by
  intro n u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
