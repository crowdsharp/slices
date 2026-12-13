import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0308-w6-lagrange-four-square-summatory`) feeding `summit-w6-lagrange-four-square-summatory` (Four-Square Summatory R₄(N) = ∑_{n≤N} r₄(n) ~ (π²/2)N² Summit):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 13, Offset m = 10) -/
def w9_s0_0308_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((13 : ℝ) * w i + (10 : ℝ))) * (∑ i : Fin n, ((13 : ℝ) * w i + (10 : ℝ)))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w9_s0_0308_spec := by
  intro n w a hw
  let s : Finset (Fin n) := Finset.univ
  let b : Fin n → ℝ := fun i => 13 * w i + 10
  have hb (i : Fin n) (_ : i ∈ s) : 0 < b i := by
    have hi := hw i
    dsimp [b]
    positivity
  rcases s.eq_empty_or_nonempty with hs | hs
  · change (∑ i ∈ s, a i)^2 ≤ (∑ i ∈ s, a i^2 / b i) * (∑ i ∈ s, b i)
    simp [hs]
  exact (div_le_iff₀ (Finset.sum_pos hb hs)).mp (Finset.sq_sum_div_le_sum_sq_div s a hb)
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
