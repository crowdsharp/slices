import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1011_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1011_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1011-w16-hamming-q5-t3-asymp`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1011-w16-hamming-q5-t3-asymp/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1011-w16-hamming-q5-t3-asymp`) feeding `summit-w16-hamming-q5-t3-asymp` (5-ary Hamming Ball V_5(n, 3) Asymptotic Horizon Summit):
    Finite-Alphabet Weighted χ²-Divergence Non-Negativity & Variance Identity (Scale α = 13/10) -/
def w9_s0_1011_spec : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < q i) →
    (∑ i : Fin n, p i) = (∑ i : Fin n, q i) →
    0 ≤ (∑ i : Fin n, ((13 : ℝ) * (p i - q i)) ^ 2 / ((10 : ℝ) * q i))

theorem target_lemma : w9_s0_1011_spec := by
  intro n p q h _
  refine Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) ?_)
  exact mul_nonneg (by norm_num : (0:ℝ) ≤ 10) (h i).le

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
