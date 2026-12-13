/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0196_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0196_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0196-azais-power-of-two-choices-load`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0196-azais-power-of-two-choices-load/ (exclude .lake/) -/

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
  exact Finset.sum_congr rfl (fun i _ => by ring1)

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

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0196-azais-power-of-two-choices-load`) feeding `summit-azais-power-of-two-choices-load` (Azar–Broder–Karlin–Upfal Power-of-Two-Choices Load Balancing Quadratic-Squaring Recurrence):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (33/39, 6/39)) -/
def w12_s0d_0196_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((33 : ℝ) / (39 : ℝ)) * (u i) ^ 2 + ((6 : ℝ) / (39 : ℝ)) * (v i) ^ 2 -
      (((33 : ℝ) / (39 : ℝ)) * u i + ((6 : ℝ) / (39 : ℝ)) * v i) ^ 2)) =
      ((198 : ℝ) / (1521 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0196_spec := by
  intro n u v
  have h := quadratic_jensen_defect Finset.univ u v (33/39)
  norm_num at h ⊢
  exact h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
