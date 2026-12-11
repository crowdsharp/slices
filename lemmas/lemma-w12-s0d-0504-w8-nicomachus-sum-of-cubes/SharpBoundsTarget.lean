/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0504_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0504_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0504-w8-nicomachus-sum-of-cubes`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0504-w8-nicomachus-sum-of-cubes/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0504-w8-nicomachus-sum-of-cubes`) feeding `summit-w8-nicomachus-sum-of-cubes` (Nicomachus's Sum-of-Cubes Theorem (4 ∑_{k=0}^n k³ = n² (n + 1)²)):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (13, 14)) -/
def w12_s0d_0504_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((13 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (14 : ℝ) * (f (j + 1) - f j))) =
      (13 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (14 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0504_spec := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
      intros
      rw [Finset.sum_range_succ, ih]
      ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
