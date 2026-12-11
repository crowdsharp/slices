/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_1258_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_1258_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-1258-differential-privacy-composition`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-1258-differential-privacy-composition/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1258-differential-privacy-composition`) feeding `summit-differential-privacy-composition` (Differential Privacy Adaptive Composition & Post-Processing Closure):
    Weighted Empirical Bias–Variance L² Decomposition Identity (Precision 12/2) -/
def w11_s0c_1258_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ) (θ : ℝ),
    (∑ i : Fin n, w i) = 1 →
    ((12 : ℝ) / (2 : ℝ)) * (∑ i : Fin n, w i * (x i - θ) ^ 2) =
      ((12 : ℝ) / (2 : ℝ)) * (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) +
      ((12 : ℝ) / (2 : ℝ)) * ((∑ j : Fin n, w j * x j) - θ) ^ 2

theorem target_lemma : w11_s0c_1258_spec := by
  intro n w x θ hw
  let μ := ∑ i, w i * x i
  have shift (t : ℝ) :
      (∑ i, w i * (x i - t)^2) = (∑ i, w i * (x i)^2) - 2*t*μ + t^2 := by
    calc
      _ = ∑ i, (w i * (x i)^2 - (2*t)*(w i*x i) + t^2*w i) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, μ, hw]
  change _ = ((12 : ℝ) / 2) * (∑ i, w i * (x i - μ)^2) + ((12 : ℝ) / 2) * (μ - θ)^2
  rw [shift θ, shift μ]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
