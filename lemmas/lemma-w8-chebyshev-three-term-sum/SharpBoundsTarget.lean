import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_chebyshev_three_term_sum_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_chebyshev_three_term_sum_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-chebyshev-three-term-sum`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-chebyshev-three-term-sum/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Three-Term Chebyshev Sum-of-Products Identity (`lemma-w8-chebyshev-three-term-sum`):
    Certifies the n = 3 pairwise non-negative expansion of Chebyshev's sum inequality. -/
def lemma_w8_chebyshev_three_term_sum_spec : Prop :=
  ∀ (a1 a2 a3 b1 b2 b3 : ℝ),
    3 * (a1 * b1 + a2 * b2 + a3 * b3) - (a1 + a2 + a3) * (b1 + b2 + b3) =
      (a1 - a2) * (b1 - b2) + (a1 - a3) * (b1 - b3) + (a2 - a3) * (b2 - b3)

theorem target_lemma : lemma_w8_chebyshev_three_term_sum_spec := by
  unfold lemma_w8_chebyshev_three_term_sum_spec
  intros
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
