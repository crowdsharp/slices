/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0619_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0619_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0619-erdos-688-covering`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0619-erdos-688-covering/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0619-erdos-688-covering`) feeding `summit-erdos-688-covering` (Erdős Problem #688 (Shifted-Prime Covering: ε_n = o(1))):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (5, 17)) -/
def w12_s0d_0619_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((5 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (17 : ℝ) * (f (j + 1) - f j))) =
      (5 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (17 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0619_spec := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
      intros
      rw [Finset.sum_range_succ, ih]
      ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
