import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0994_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0994_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0994-w9-dirichlet-eta2-sums`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0994-w9-dirichlet-eta2-sums/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0994-w9-dirichlet-eta2-sums`) feeding `summit-w9-dirichlet-eta2-sums` (Dirichlet Eta η(2) = ∑ (-1)^{k-1}/k² → π²/12 Summit):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (11, 26)) -/
def w12_s0d_0994_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((11 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (26 : ℝ) * (f (j + 1) - f j))) =
      (11 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (26 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0994_spec := by
  intro N f
  let F (j : ℕ) : ℝ := 11 * (f (j + 1) - f j) + 26 * f j
  calc
    _ = ∑ j ∈ Finset.range N, (F (j + 1) - F j) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [F]
      ring
    _ = F N - F 0 := Finset.sum_range_sub F N
    _ = _ := by dsimp only [F]; ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
