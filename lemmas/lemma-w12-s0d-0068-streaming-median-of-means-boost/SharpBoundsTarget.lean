/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0068_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0068_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0068-streaming-median-of-means-boost`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0068-streaming-median-of-means-boost/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin

/- @donor: two-branch-quadratic-jensen-defect | Exact variance of a two-branch mixture with arbitrary finite index and real weight. -/
section CrowdSharpDonor

theorem quadratic_jensen_defect {ι : Type*} (s : Finset ι) (u v : ι → ℝ) (p : ℝ) :
    (∑ i ∈ s, (p * (u i)^2 + (1-p) * (v i)^2 - (p*u i+(1-p)*v i)^2)) =
      (p*(1-p)) * (∑ i ∈ s, (u i-v i)^2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

example {n : ℕ} (u v : Fin n → ℝ) :
    (∑ i, ((1/2 : ℝ) * (u i)^2 + (1/2 : ℝ) * (v i)^2 -
      ((1/2 : ℝ)*u i+(1/2 : ℝ)*v i)^2)) =
      (1/4 : ℝ) * (∑ i, (u i-v i)^2) := by
  have h := quadratic_jensen_defect Finset.univ u v (1/2)
  norm_num at h ⊢
  exact h

end CrowdSharpDonor
/- @end_donor -/

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0068-streaming-median-of-means-boost`) feeding `summit-streaming-median-of-means-boost` (Streaming Tug-of-War / AMS Variance-to-Chebyshev & Median-of-Means Exponential Boosting Theorem):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (28/31, 3/31)) -/
def w12_s0d_0068_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((28 : ℝ) / (31 : ℝ)) * (u i) ^ 2 + ((3 : ℝ) / (31 : ℝ)) * (v i) ^ 2 -
      (((28 : ℝ) / (31 : ℝ)) * u i + ((3 : ℝ) / (31 : ℝ)) * v i) ^ 2)) =
      ((84 : ℝ) / (961 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0068_spec := by
  intro n u v
  have h := quadratic_jensen_defect Finset.univ u v (28/31)
  norm_num at h ⊢
  exact h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
