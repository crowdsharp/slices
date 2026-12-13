/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1110_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1110_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1110-halls-cube-square-gap-conjecture`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1110-halls-cube-square-gap-conjecture/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1110-halls-cube-square-gap-conjecture`) feeding `summit-halls-cube-square-gap-conjecture` (Hall's Conjecture (Effective Lower Bound |x³ − y²| ≥ c · x^{1/2 − ε} for Integer Cubes and Squares)):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 38, Offset m = 12) -/
def w9_s0_1110_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((38 : ℝ) * w i + (12 : ℝ))) * (∑ i : Fin n, ((38 : ℝ) * w i + (12 : ℝ)))

theorem target_lemma : w9_s0_1110_spec := by
  intro n w lam hw
  have hp (i : Fin n) : (0 : ℝ) < 38 * w i + 12 := by linarith only [hw i]
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := fun i => (lam i)^2 / (38 * w i + 12))
    (g := fun i => 38 * w i + 12) (r := lam)
    (fun i _ => div_nonneg (sq_nonneg _) (hp i).le)
    (fun i _ => (hp i).le)
    (fun i _ => by rw [div_mul_cancel₀ _ (hp i).ne'])
  exact h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
