import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0759-w16-centered-pent-asymp`) feeding `summit-w16-centered-pent-asymp` (Centered Pentagonal Numbers C₅(n) Asymptotic Horizon Summit):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 20, Offset m = 3) -/
def w9_s0_0759_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((20 : ℝ) * w i + (3 : ℝ))) * (∑ i : Fin n, ((20 : ℝ) * w i + (3 : ℝ)))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas



theorem target_lemma : w9_s0_0759_spec := by
  intro n w a hw
  let s : Finset (Fin n) := Finset.univ
  let b : Fin n → ℝ := fun i => 20 * w i + 3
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
