import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_bayes_minimax_error_tv_duality/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Equal-Prior Bayes Testing Error vs. Total Variation Identity (min_φ (E₀[φ] + E₁[1 − φ]) = 1 − (1/2) ∑ |p₁ − p₀|) (`lemma-bayes-minimax-error-tv-duality`): Specializes Neyman–Pearson at threshold k = 1 via min(a, b) = (a + b − |a − b|)/2 to prove Le Cam's exact testing identity between minimum Type-I + Type-II error sum and total variation distance. -/
def lemma_bayes_minimax_error_tv_duality_spec : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (p0 p1 : Ω → ℝ),
    (∑ x : Ω, p0 x = 1) → (∑ x : Ω, p1 x = 1) →
    (∑ x : Ω, min (p0 x) (p1 x)) = 1 - (1 / 2 : ℝ) * (∑ x : Ω, |p1 x - p0 x|)

theorem target_lemma : lemma_bayes_minimax_error_tv_duality_spec := by
  intro Ω _ p0 p1 h0 h1
  calc
    _ = ∑ x : Ω, ((1 / 2 : ℝ) * (p0 x + p1 x - |p1 x - p0 x|)) := by
      apply Finset.sum_congr rfl
      intro x _
      rcases le_total (p0 x) (p1 x) with h | h
      · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
        linarith only
      · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
        linarith only
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, h0, h1]
      ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
