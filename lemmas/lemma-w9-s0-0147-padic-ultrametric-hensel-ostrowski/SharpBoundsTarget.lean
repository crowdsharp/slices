import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0147_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0147_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0147-padic-ultrametric-hensel-ostrowski`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0147-padic-ultrametric-hensel-ostrowski/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0147-padic-ultrametric-hensel-ostrowski`) feeding `summit-padic-ultrametric-hensel-ostrowski` (p-Adic Analysis Summit (Ultrametric Valuation, Hensel Lifting & Ostrowski Product)):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 37, Offset m = 5) -/
def w9_s0_0147_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((37 : ℝ) * w i + (5 : ℝ))) * (∑ i : Fin n, ((37 : ℝ) * w i + (5 : ℝ)))

theorem target_lemma : w9_s0_0147_spec := by
  intro n w lam hw
  let g (i : Fin n) := (37 : ℝ) * w i + 5
  have hp (i : Fin n) : 0 < g i := by
    dsimp only [g]
    linarith [hw i]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => div_nonneg (sq_nonneg _) (hp i).le) (fun i _ => (hp i).le) ?_
  intro i hi
  exact (div_mul_cancel₀ _ (hp i).ne').symm.le

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
