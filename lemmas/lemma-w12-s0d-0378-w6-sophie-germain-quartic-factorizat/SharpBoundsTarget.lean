/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0378_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0378_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0378-w6-sophie-germain-quartic-factorizat`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0378-w6-sophie-germain-quartic-factorizat/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0378-w6-sophie-germain-quartic-factorizat`) feeding `summit-w6-sophie-germain-quartic-factorization` (Sophie Germain's Factorization Identity (a⁴ + 4 b⁴ = (a² − 2ab + 2b²)(a² + 2ab + 2b²))):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (10, 11)) -/
def w12_s0d_0378_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((10 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (11 : ℝ) * (f (j + 1) - f j))) =
      (10 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (11 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0378_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

#print axioms target_lemma

end CrowdSharp.Lemmas
