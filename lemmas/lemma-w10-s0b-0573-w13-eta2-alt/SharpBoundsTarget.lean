import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0573_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0573_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0573-w13-eta2-alt`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0573-w13-eta2-alt/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0573-w13-eta2-alt`) feeding `summit-w13-eta2-alt` (Dirichlet Eta η(2) Alternating Bracket Summit):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 41, Offset 15) -/
def w10_s0b_0573_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (41 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (30 : ℝ))) =
      (41 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (30 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_0573_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
