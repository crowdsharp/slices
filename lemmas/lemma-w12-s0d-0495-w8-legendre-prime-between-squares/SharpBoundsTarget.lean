/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0495_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0495_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0495-w8-legendre-prime-between-squares`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0495-w8-legendre-prime-between-squares/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0495-w8-legendre-prime-between-squares`) feeding `summit-w8-legendre-prime-between-squares` (Legendre's Conjecture (Always a Prime Strictly Between n² and (n + 1)²)):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (4, 14)) -/
def w12_s0d_0495_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((4 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (14 : ℝ) * (f (j + 1) - f j))) =
      (4 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (14 : ℝ) * (f N - f 0)


theorem target_lemma : w12_s0d_0495_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    change _ = (4 : ℝ) * ((f (N+2) - f (N+1)) - (f 1-f 0)) + 14*(f (N+1)-f 0)
    ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
