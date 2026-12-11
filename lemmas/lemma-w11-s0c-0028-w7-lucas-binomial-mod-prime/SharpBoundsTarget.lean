/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0028_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0028_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0028-w7-lucas-binomial-mod-prime`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0028-w7-lucas-binomial-mod-prime/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0028-w7-lucas-binomial-mod-prime`) feeding `summit-w7-lucas-binomial-mod-prime` (Lucas's Binomial Theorem (C(m, n) ≡ C(m / p, n / p) · C(m % p, n % p) mod p)):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 29, Base m = 2) -/
def w11_s0c_0028_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((29 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (2 : ℝ) * (A (j + 1) - A j))) =
      (29 : ℝ) * (A N * B N - A 0 * B 0) + (2 : ℝ) * (A N - A 0)

theorem target_lemma : w11_s0c_0028_spec := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
      intros
      rw [Finset.sum_range_succ, ih]
      ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
