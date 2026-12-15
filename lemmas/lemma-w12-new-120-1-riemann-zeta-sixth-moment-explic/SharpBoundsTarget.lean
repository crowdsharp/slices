import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_new_120_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_new_120_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-new-120-1-riemann-zeta-sixth-moment-explic`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-new-120-1-riemann-zeta-sixth-moment-explic/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-120-1-riemann-zeta-sixth-moment-explic`) feeding `summit-w12-riemann-zeta-sixth-moment-explicit-conrey-ghosh-frontier` (Conrey–Ghosh–Gonek Sixth-Moment Leading Constant 42/9! Explicit Remainder Frontier):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (19, 11)) -/
def w12_new_120_1_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((19 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (11 : ℝ) * (f (j + 1) - f j))) =
      (19 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (11 : ℝ) * (f N - f 0)

theorem target_lemma : w12_new_120_1_spec := by
  intro N f
  let F (j : ℕ) : ℝ := 19 * (f (j+1) - f j) + 11 * f j
  calc
    _ = ∑ j ∈ Finset.range N, (F (j+1)-F j) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [F]
      ring
    _ = F N - F 0 := Finset.sum_range_sub F N
    _ = _ := by dsimp only [F]; ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
