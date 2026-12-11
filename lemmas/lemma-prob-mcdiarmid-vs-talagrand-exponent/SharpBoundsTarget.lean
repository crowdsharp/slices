/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.prob_mcdiarmid_vs_talagrand_exponent : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : prob_mcdiarmid_vs_talagrand_exponent := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-prob-mcdiarmid-vs-talagrand-exponent`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-prob-mcdiarmid-vs-talagrand-exponent/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# McDiarmid Tail Exponent (2 / ∑ c_i² = 2 at Unit Norm) vs. Talagrand Convex-Distance Exponent (1/4): 1/4 < 2
CrowdSharp Structural Lemma `lemma-prob-mcdiarmid-vs-talagrand-exponent` (Probabilistic Combinatorics & Percolation — `summit-mcdiarmid-bounded-differences`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-prob-mcdiarmid-vs-talagrand-exponent`. -/
def prob_mcdiarmid_vs_talagrand_exponent : Prop :=
  (1 : ℝ) / 4 < 1 / 2 ∧ (1 : ℝ) / 2 < 2

theorem target_lemma : prob_mcdiarmid_vs_talagrand_exponent := by
  norm_num [prob_mcdiarmid_vs_talagrand_exponent]

#print axioms target_lemma

end CrowdSharp.Lemmas
