/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1139_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1139_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1139-w6-geometric-series-partial-sum`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1139-w6-geometric-series-partial-sum/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1139-w6-geometric-series-partial-sum`) feeding `summit-w6-geometric-series-partial-sum` (Finite Geometric Series Identity ((1 − r) ∑_{k=0}^n r^k = 1 − r^{n+1} for All n ∈ ℕ, r ∈ ℝ)):
    Weighted Hilbert–Sobolev Parallelogram & Energy Splitting Lemma (Weights (30, 13)) -/
def w9_s0_1139_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (((30 : ℝ) * u i + (13 : ℝ) * v i) ^ 2 + ((30 : ℝ) * u i - (13 : ℝ) * v i) ^ 2)) =
      2 * (∑ i : Fin d, ((900 : ℝ) * (u i) ^ 2 + (169 : ℝ) * (v i) ^ 2))

theorem target_lemma : w9_s0_1139_spec := by
  intro n u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
