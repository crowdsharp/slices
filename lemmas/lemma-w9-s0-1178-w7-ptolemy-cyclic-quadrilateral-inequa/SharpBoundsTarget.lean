/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1178_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1178_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1178-w7-ptolemy-cyclic-quadrilateral-inequa`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1178-w7-ptolemy-cyclic-quadrilateral-inequa/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1178-w7-ptolemy-cyclic-quadrilateral-inequa`) feeding `summit-w7-ptolemy-cyclic-quadrilateral-inequality` (Ptolemy's Inequality (|z₁ − z₃| |z₂ − z₄| ≤ |z₁ − z₂| |z₃ − z₄| + |z₂ − z₃| |z₄ − z₁|)):
    Weighted Hilbert–Sobolev Parallelogram & Energy Splitting Lemma (Weights (32, 14)) -/
def w9_s0_1178_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (((32 : ℝ) * u i + (14 : ℝ) * v i) ^ 2 + ((32 : ℝ) * u i - (14 : ℝ) * v i) ^ 2)) =
      2 * (∑ i : Fin d, ((1024 : ℝ) * (u i) ^ 2 + (196 : ℝ) * (v i) ^ 2))

theorem target_lemma : w9_s0_1178_spec := by
  intro n u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
