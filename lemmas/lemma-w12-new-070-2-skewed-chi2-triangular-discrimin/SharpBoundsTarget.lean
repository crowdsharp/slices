import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_new_070_2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_new_070_2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-new-070-2-skewed-chi2-triangular-discrimin`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-new-070-2-skewed-chi2-triangular-discrimin/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-070-2-skewed-chi2-triangular-discrimin`) feeding `summit-w12-skewed-chi2-triangular-discrimination-u11` (Skewed Pearson–Neyman χ² vs. Triangular-Discrimination All-n f-Divergence Theorem (Weight u = 11)):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (34/41, 7/41)) -/
def w12_new_070_2_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((34 : ℝ) / (41 : ℝ)) * (u i) ^ 2 + ((7 : ℝ) / (41 : ℝ)) * (v i) ^ 2 -
      (((34 : ℝ) / (41 : ℝ)) * u i + ((7 : ℝ) / (41 : ℝ)) * v i) ^ 2)) =
      ((238 : ℝ) / (1681 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_new_070_2_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
