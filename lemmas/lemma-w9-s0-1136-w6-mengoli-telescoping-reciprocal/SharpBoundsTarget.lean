/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1136_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1136_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1136-w6-mengoli-telescoping-reciprocal`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1136-w6-mengoli-telescoping-reciprocal/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1136-w6-mengoli-telescoping-reciprocal`) feeding `summit-w6-mengoli-telescoping-reciprocal` (Mengoli's Telescoping Reciprocal Series (∑_{k=1}^n 1/(k(k+1)) = n / (n + 1) < 1)):
    Weighted Hilbert–Sobolev Parallelogram & Energy Splitting Lemma (Weights (27, 13)) -/
def w9_s0_1136_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (((27 : ℝ) * u i + (13 : ℝ) * v i) ^ 2 + ((27 : ℝ) * u i - (13 : ℝ) * v i) ^ 2)) =
      2 * (∑ i : Fin d, ((729 : ℝ) * (u i) ^ 2 + (169 : ℝ) * (v i) ^ 2))

theorem target_lemma : w9_s0_1136_spec := by
  intro n u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
