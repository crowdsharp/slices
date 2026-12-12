import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0120_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0120_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0120-maclaurin-nesbitt-motzkin`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0120-maclaurin-nesbitt-motzkin/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0120-maclaurin-nesbitt-motzkin`) feeding `summit-maclaurin-nesbitt-motzkin` (Newton–Maclaurin, Nesbitt–Shapiro, Schur & Motzkin Polynomial):
    Weighted Hilbert–Sobolev Parallelogram & Energy Splitting Lemma (Weights (10, 5)) -/
def w9_s0_0120_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (((10 : ℝ) * u i + (5 : ℝ) * v i) ^ 2 + ((10 : ℝ) * u i - (5 : ℝ) * v i) ^ 2)) =
      2 * (∑ i : Fin d, ((100 : ℝ) * (u i) ^ 2 + (25 : ℝ) * (v i) ^ 2))

theorem target_lemma : w9_s0_0120_spec := by
  intro d u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
