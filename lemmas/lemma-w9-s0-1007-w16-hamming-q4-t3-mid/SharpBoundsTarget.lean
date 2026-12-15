import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1007_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1007_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1007-w16-hamming-q4-t3-mid`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1007-w16-hamming-q4-t3-mid/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1007-w16-hamming-q4-t3-mid`) feeding `summit-w16-hamming-q4-t3-mid` (4-ary Hamming Ball V_4(n, 3) Mid-Scale Envelope Summit):
    Finite-Alphabet Weighted χ²-Divergence Non-Negativity & Variance Identity (Scale α = 9/10) -/
def w9_s0_1007_spec : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < q i) →
    (∑ i : Fin n, p i) = (∑ i : Fin n, q i) →
    0 ≤ (∑ i : Fin n, ((9 : ℝ) * (p i - q i)) ^ 2 / ((10 : ℝ) * q i))

theorem target_lemma : w9_s0_1007_spec := by
  intro n p q hq _
  apply Finset.sum_nonneg
  intro i _
  have hi := hq i
  positivity

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
