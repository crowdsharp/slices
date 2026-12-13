import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0757_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0757_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0757-w16-centered-pent`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0757-w16-centered-pent/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0757-w16-centered-pent`) feeding `summit-w16-centered-pent` (Centered Pentagonal Numbers C₅(n) Cumulative Growth Summit):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 18, Offset m = 3) -/
def w9_s0_0757_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((18 : ℝ) * w i + (3 : ℝ))) * (∑ i : Fin n, ((18 : ℝ) * w i + (3 : ℝ)))

theorem target_lemma : w9_s0_0757_spec := by
  intro n w lam hw
  let weight (i : Fin n) : ℝ := 18 * w i + 3
  have hpos (i : Fin n) : 0 < weight i := by
    have := hw i
    dsimp only [weight]
    positivity
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => div_nonneg (sq_nonneg _) (hpos i).le) (fun i _ => (hpos i).le) ?_
  exact fun i _ => (div_mul_cancel₀ _ (hpos i).ne').ge

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
