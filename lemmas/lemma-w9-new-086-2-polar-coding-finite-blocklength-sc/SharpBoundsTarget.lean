import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_new_086_2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_new_086_2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-new-086-2-polar-coding-finite-blocklength-sc`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-new-086-2-polar-coding-finite-blocklength-sc/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-086-2-polar-coding-finite-blocklength-sc`) feeding `summit-w9-polar-coding-finite-blocklength-scaling-frontier` (Arıkan Polar Coding Finite-Blocklength Scaling Exponent μ* ≈ 3.627 Frontier):
    Finite-Alphabet Weighted χ²-Divergence Non-Negativity & Variance Identity (Scale α = 4/6) -/
def w9_new_086_2_spec : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < q i) →
    (∑ i : Fin n, p i) = (∑ i : Fin n, q i) →
    0 ≤ (∑ i : Fin n, ((4 : ℝ) * (p i - q i)) ^ 2 / ((6 : ℝ) * q i))

theorem target_lemma : w9_new_086_2_spec := by
  intro n p q hq _
  apply Finset.sum_nonneg
  intro i _
  have hi := hq i
  positivity

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
