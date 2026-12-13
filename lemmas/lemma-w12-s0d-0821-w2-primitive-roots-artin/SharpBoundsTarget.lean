import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0821_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0821_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0821-w2-primitive-roots-artin`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0821-w2-primitive-roots-artin/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0821-w2-primitive-roots-artin`) feeding `summit-w2-primitive-roots-artin` (Least Primitive Roots g(p) & Multiplicative Order Frontiers Summit):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (2, 22)) -/
def w12_s0d_0821_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((2 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (22 : ℝ) * (f (j + 1) - f j))) =
      (2 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (22 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0821_spec := by
  intro N f
  let d (j : ℕ) := f (j + 1) - f j
  have hterm (j : ℕ) : f (j + 2) - 2 * f (j + 1) + f j = d (j + 1) - d j := by
    unfold d
    ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub]
  rfl

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
