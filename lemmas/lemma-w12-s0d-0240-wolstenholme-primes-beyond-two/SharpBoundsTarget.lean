/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0240_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0240_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0240-wolstenholme-primes-beyond-two`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0240-wolstenholme-primes-beyond-two/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0240-wolstenholme-primes-beyond-two`) feeding `summit-wolstenholme-primes-beyond-two` (Third Wolstenholme Prime Existence Conjecture (p > 2,124,679 With C(2p, p) ≡ 2 mod p⁴)):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (36, 7)) -/
def w12_s0d_0240_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((36 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (7 : ℝ) * (f (j + 1) - f j))) =
      (36 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (7 : ℝ) * (f N - f 0)


theorem target_lemma : w12_s0d_0240_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    change _ = (36 : ℝ) * ((f (N+2) - f (N+1)) - (f 1-f 0)) + 7*(f (N+1)-f 0)
    ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
