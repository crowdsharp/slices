import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0134_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0134_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0134-randomized-verification-pcp`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0134-randomized-verification-pcp/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0134-randomized-verification-pcp`) feeding `summit-randomized-verification-pcp` (Randomized Verification & PCP Soundness Summit (Freivalds, Schwartz–Zippel & Håstad)):
    Finite-Alphabet Weighted χ²-Divergence Non-Negativity & Variance Identity (Scale α = 24/5) -/
def w9_s0_0134_spec : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < q i) →
    (∑ i : Fin n, p i) = (∑ i : Fin n, q i) →
    0 ≤ (∑ i : Fin n, ((24 : ℝ) * (p i - q i)) ^ 2 / ((5 : ℝ) * q i))

theorem target_lemma : w9_s0_0134_spec := by
  intro n p q hq _
  exact Finset.sum_nonneg fun i _ => by have := hq i; positivity

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
