/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_1244_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_1244_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-1244-mcdiarmid-bounded-differences`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-1244-mcdiarmid-bounded-differences/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/- @donor: finite-weighted-bias-variance | Square loss around an arbitrary center splits at the weighted mean. -/
section CrowdSharpDonor

theorem crowdsharp_weighted_square_loss {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (θ : ℝ)
    (hw : ∑ i ∈ s, w i = 1) :
    let μ := ∑ i ∈ s, w i * x i
    ∑ i ∈ s, w i * (x i - θ)^2 =
      (∑ i ∈ s, w i * (x i - μ)^2) + (μ - θ)^2 := by
  let μ := ∑ i ∈ s, w i * x i
  change ∑ i ∈ s, w i * (x i - θ)^2 = _
  have hcenter : ∑ i ∈ s, w i * (x i - μ) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
    exact sub_self _
  calc
    ∑ i ∈ s, w i * (x i - θ)^2 =
        ∑ i ∈ s, (w i * (x i - μ)^2 + w i * (x i - μ) * (2*(μ-θ)) + w i * (μ-θ)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hcenter,
        ← Finset.sum_mul, hw]
      ring

example (a b : ℝ) : (a-b)^2 = (a-a)^2 + (a-b)^2 := by
  simpa using crowdsharp_weighted_square_loss ({0} : Finset ℕ) (fun _ => 1) (fun _ => a) b (by simp)

end CrowdSharpDonor
/- @end_donor -/

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1244-mcdiarmid-bounded-differences`) feeding `summit-mcdiarmid-bounded-differences` (McDiarmid's Bounded-Differences Concentration Inequality):
    Weighted Empirical Bias–Variance L² Decomposition Identity (Precision 41/30) -/
def w11_s0c_1244_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ) (θ : ℝ),
    (∑ i : Fin n, w i) = 1 →
    ((41 : ℝ) / (30 : ℝ)) * (∑ i : Fin n, w i * (x i - θ) ^ 2) =
      ((41 : ℝ) / (30 : ℝ)) * (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) +
      ((41 : ℝ) / (30 : ℝ)) * ((∑ j : Fin n, w j * x j) - θ) ^ 2

theorem target_lemma : w11_s0c_1244_spec := by
  intro n w x θ hw
  have h := congrArg (fun v : ℝ => (41/30 : ℝ) * v)
    (crowdsharp_weighted_square_loss Finset.univ w x θ hw)
  simpa only [mul_add] using h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
