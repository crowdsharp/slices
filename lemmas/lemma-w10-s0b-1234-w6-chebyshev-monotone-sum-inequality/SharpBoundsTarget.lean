/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1234_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1234_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1234-w6-chebyshev-monotone-sum-inequality`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1234-w6-chebyshev-monotone-sum-inequality/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1234-w6-chebyshev-monotone-sum-inequality`) feeding `summit-w6-chebyshev-monotone-sum-inequality` (Chebyshev's Monotone Sum Inequality (n ∑ a_i b_i ≥ (∑ a_i)(∑ b_i) for Co-Monotone Sequences)):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 5, Offset 9) -/
def w10_s0b_1234_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (5 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (18 : ℝ))) =
      (5 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (18 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_1234_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

#print axioms target_lemma

end CrowdSharp.Lemmas
