/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.prob_efron_stein_bounded_diff_quarter : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : prob_efron_stein_bounded_diff_quarter := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-prob-efron-stein-bounded-diff-quarter`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-prob-efron-stein-bounded-diff-quarter/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Efron–Stein Bounded-Difference Coordinate Variance: |X − Y| ≤ c ⟹ (1/2) E[(X − Y)²] ≤ (1/2) c² ( symmetric swap ) and Range [a, a+c] Variance ≤ c² / 4
CrowdSharp Structural Lemma `lemma-prob-efron-stein-bounded-diff-quarter` (Probabilistic Combinatorics & Percolation — `summit-mcdiarmid-bounded-differences`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-prob-efron-stein-bounded-diff-quarter`. -/
def prob_efron_stein_bounded_diff_quarter : Prop :=
  ∀ d c : ℝ, 0 ≤ d → d ≤ c → (d / 2) ^ 2 ≤ (c ^ 2) / 4

theorem target_lemma : prob_efron_stein_bounded_diff_quarter := by
  intro d c hd hdc
  nlinarith [mul_nonneg hd (sub_nonneg.mpr hdc), mul_nonneg (sub_nonneg.mpr hdc) (hd.trans hdc)]

#print axioms target_lemma

end CrowdSharp.Lemmas
