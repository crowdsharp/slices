/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1048_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1048_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1048-rotas-basis-conjecture`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1048-rotas-basis-conjecture/ (exclude .lake/) -/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1048-rotas-basis-conjecture`) feeding `summit-rotas-basis-conjecture` (Rota's Basis Conjecture (n Disjoint Transversal Bases from n Bases of ℝ^n)):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 24, Offset 4) -/
def w10_s0b_1048_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (24 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (8 : ℝ))) =
      (24 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (8 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_1048_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
