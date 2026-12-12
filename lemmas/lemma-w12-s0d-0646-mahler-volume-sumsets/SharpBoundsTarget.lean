import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0646_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0646_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0646-mahler-volume-sumsets`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0646-mahler-volume-sumsets/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0646-mahler-volume-sumsets`) feeding `summit-mahler-volume-sumsets` (Mahler Volume, Rogers–Shephard, Cauchy–Davenport & Discrepancy):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (32, 17)) -/
def w12_s0d_0646_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((32 : ℝ) * u i + (17 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((32 : ℝ) * u i - (17 : ℝ) * v i) ^ 2) =
      (2048 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (578 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0646_spec := by
  intro d u v
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
