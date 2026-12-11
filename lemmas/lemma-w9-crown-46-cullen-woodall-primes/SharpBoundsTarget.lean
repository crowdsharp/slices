import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_crown_46_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_crown_46_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-crown-46-cullen-woodall-primes`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-crown-46-cullen-woodall-primes/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-crown-46-cullen-woodall-primes`) feeding `summit-cullen-woodall-primes` (Infinitude of Cullen, Woodall, Factorial & Primorial Primes):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 24, Offset m = 15) -/
def w9_crown_46_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((24 : ℝ) * w i + (15 : ℝ))) * (∑ i : Fin n, ((24 : ℝ) * w i + (15 : ℝ)))

theorem target_lemma : w9_crown_46_spec := by
  intro n w lam hw
  let g (i : Fin n) : ℝ := 24 * w i + 15
  change (∑ i : Fin n, lam i) ^ 2 ≤ (∑ i : Fin n, lam i ^ 2 / g i) * (∑ i : Fin n, g i)
  have hg (i) : 0 < g i := by dsimp only [g]; linarith only [hw i]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => div_nonneg (sq_nonneg _) (hg i).le) (fun i _ => (hg i).le) ?_
  intro i _
  rw [div_mul_cancel₀ _ (hg i).ne']

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
