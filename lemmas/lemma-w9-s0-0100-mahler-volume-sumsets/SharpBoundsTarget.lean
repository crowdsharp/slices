import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0100_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0100_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0100-mahler-volume-sumsets`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0100-mahler-volume-sumsets/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0100-mahler-volume-sumsets`) feeding `summit-mahler-volume-sumsets` (Mahler Volume, Rogers–Shephard, Cauchy–Davenport & Discrepancy):
    Weighted Hilbert–Sobolev Parallelogram & Energy Splitting Lemma (Weights (27, 4)) -/
def w9_s0_0100_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (((27 : ℝ) * u i + (4 : ℝ) * v i) ^ 2 + ((27 : ℝ) * u i - (4 : ℝ) * v i) ^ 2)) =
      2 * (∑ i : Fin d, ((729 : ℝ) * (u i) ^ 2 + (16 : ℝ) * (v i) ^ 2))

theorem target_lemma : w9_s0_0100_spec := by
  intro d u v
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
