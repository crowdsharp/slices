import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0540_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0540_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0540-erdos-straus`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0540-erdos-straus/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0540-erdos-straus`) feeding `summit-erdos-straus` (Erdős–Straus Conjecture (4/n = 1/x + 1/y + 1/z)):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (8, 15)) -/
def w12_s0d_0540_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((8 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (15 : ℝ) * (f (j + 1) - f j))) =
      (8 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (15 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0540_spec := by
  intro N f
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; ring
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
