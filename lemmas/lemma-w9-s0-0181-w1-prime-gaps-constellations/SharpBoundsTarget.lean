import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0181_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0181_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0181-w1-prime-gaps-constellations`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0181-w1-prime-gaps-constellations/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0181-w1-prime-gaps-constellations`) feeding `summit-w1-prime-gaps-constellations` (Prime Gaps, Twin/Cousin/Sexy Constellations & Prime-Index Thresholds Summit):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 34, Offset m = 6) -/
def w9_s0_0181_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((34 : ℝ) * w i + (6 : ℝ))) * (∑ i : Fin n, ((34 : ℝ) * w i + (6 : ℝ)))

theorem target_lemma : w9_s0_0181_spec := by
  intro n w lam hw
  by_cases hn : n = 0
  · subst n
    simp
  let weight (i : Fin n) : ℝ := 34 * w i + 6
  have hpos : ∀ i ∈ Finset.univ, 0 < weight i := by
    intro i _
    have := hw i
    dsimp only [weight]
    positivity
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have ht := Finset.sum_pos hpos Finset.univ_nonempty
  have hh := (div_le_iff₀ ht).1
    (Finset.sq_sum_div_le_sum_sq_div Finset.univ lam hpos)
  exact hh

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
