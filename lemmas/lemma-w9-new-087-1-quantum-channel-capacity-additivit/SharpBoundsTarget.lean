import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_new_087_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_new_087_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-new-087-1-quantum-channel-capacity-additivit`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-new-087-1-quantum-channel-capacity-additivit/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-087-1-quantum-channel-capacity-additivit`) feeding `summit-w9-quantum-channel-capacity-additivity-frontier` (Quantum Shannon Regularized Capacity, Holevo–Hastings Non-Additivity & Rényi Security Frontier):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 6, Offset m = 6) -/
def w9_new_087_1_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((6 : ℝ) * w i + (6 : ℝ))) * (∑ i : Fin n, ((6 : ℝ) * w i + (6 : ℝ)))

theorem target_lemma : w9_new_087_1_spec := by
  intro n w lam hw
  let g (i : Fin n) : ℝ := 6 * w i + 6
  change (∑ i : Fin n, lam i) ^ 2 ≤ (∑ i : Fin n, lam i ^ 2 / g i) * (∑ i : Fin n, g i)
  have hg (i) : 0 < g i := by dsimp only [g]; linarith only [hw i]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => div_nonneg (sq_nonneg _) (hg i).le) (fun i _ => (hg i).le) ?_
  intro i _
  rw [div_mul_cancel₀ _ (hg i).ne']

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
