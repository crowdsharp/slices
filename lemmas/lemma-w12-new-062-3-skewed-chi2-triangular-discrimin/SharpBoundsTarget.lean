/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_new_062_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_new_062_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-new-062-3-skewed-chi2-triangular-discrimin`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-new-062-3-skewed-chi2-triangular-discrimin/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-062-3-skewed-chi2-triangular-discrimin`) feeding `summit-w12-skewed-chi2-triangular-discrimination-u3` (Skewed Pearson–Neyman χ² vs. Triangular-Discrimination All-n f-Divergence Theorem (Weight u = 3)):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (11/18, 7/18)) -/
def w12_new_062_3_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((11 : ℝ) / (18 : ℝ)) * (u i) ^ 2 + ((7 : ℝ) / (18 : ℝ)) * (v i) ^ 2 -
      (((11 : ℝ) / (18 : ℝ)) * u i + ((7 : ℝ) / (18 : ℝ)) * v i) ^ 2)) =
      ((77 : ℝ) / (324 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_new_062_3_spec := by
  intro n u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
