import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1226-w8-sylvester-frobenius-coin-two`) feeding `summit-w8-sylvester-frobenius-coin-two` (Sylvester's Two-Coin Frobenius Number Theorem (g(a, b) = ab − a − b for Coprime a, b ≥ 2)):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 6, Offset m = 16) -/
def w9_s0_1226_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((6 : ℝ) * w i + (16 : ℝ))) * (∑ i : Fin n, ((6 : ℝ) * w i + (16 : ℝ)))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w9_s0_1226_spec := by
  intro n w a hw
  let s : Finset (Fin n) := Finset.univ
  let b : Fin n → ℝ := fun i => 6 * w i + 16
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
