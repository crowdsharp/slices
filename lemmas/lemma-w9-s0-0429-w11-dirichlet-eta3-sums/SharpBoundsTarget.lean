import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0429_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0429_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0429-w11-dirichlet-eta3-sums`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0429-w11-dirichlet-eta3-sums/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0429-w11-dirichlet-eta3-sums`) feeding `summit-w11-dirichlet-eta3-sums` (Dirichlet Eta η(3) = ∑ (-1)^{k-1}/k³ → (3/4)ζ(3) Summit):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 23, Offset m = 13) -/
def w9_s0_0429_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((23 : ℝ) * w i + (13 : ℝ))) * (∑ i : Fin n, ((23 : ℝ) * w i + (13 : ℝ)))

theorem target_lemma : w9_s0_0429_spec := by
  intro n w lam hw
  let g (i : Fin n) : ℝ := 23 * w i + 13
  change (∑ i : Fin n, lam i) ^ 2 ≤ (∑ i : Fin n, lam i ^ 2 / g i) * (∑ i : Fin n, g i)
  have hg (i) : 0 < g i := by dsimp only [g]; linarith only [hw i]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => div_nonneg (sq_nonneg _) (hg i).le) (fun i _ => (hg i).le) ?_
  intro i _
  rw [div_mul_cancel₀ _ (hg i).ne']

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
