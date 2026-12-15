import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0335_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0335_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0335-w7-carmichael-totient-ratio`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0335-w7-carmichael-totient-ratio/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0335-w7-carmichael-totient-ratio`) feeding `summit-w7-carmichael-totient-ratio` (Divisor-to-Totient Oscillation Ratio σ(n)/φ(n) Summit):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 3, Offset m = 11) -/
def w9_s0_0335_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((3 : ℝ) * w i + (11 : ℝ))) * (∑ i : Fin n, ((3 : ℝ) * w i + (11 : ℝ)))

theorem target_lemma : w9_s0_0335_spec := by
  intro n w lam hw
  let g (i : Fin n) : ℝ := 3 * w i + 11
  change (∑ i : Fin n, lam i) ^ 2 ≤ (∑ i : Fin n, lam i ^ 2 / g i) * (∑ i : Fin n, g i)
  have hg (i) : 0 < g i := by dsimp only [g]; linarith only [hw i]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => div_nonneg (sq_nonneg _) (hg i).le) (fun i _ => (hg i).le) ?_
  intro i _
  rw [div_mul_cancel₀ _ (hg i).ne']

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
