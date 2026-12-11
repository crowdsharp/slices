import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Sidorenko Cherry K_{1,2} Homomorphism Inequality (n · ∑_u deg(u)² ≥ (∑_u deg(u))²) (`lemma-sidorenko-k12-cherry-cauchy-schwarz`): Proves Sidorenko's inequality for the 2-edge cherry K_{1,2} on every target graph (including loops/weights): hom(K_{1,2}, G) = ∑_u d(u)², and Cauchy–Schwarz gives (∑_u d(u))² ≤ n ∑_u d(u)². -/
def lemma_sidorenko_k12_cherry_cauchy_schwarz_spec : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℝ),
    (((∑ u : Fin n, d u) / ((n : ℝ) ^ 2)) ^ 2) ≤
      ((∑ u : Fin n, (d u) ^ 2) / ((n : ℝ) ^ 3))

theorem target_lemma : lemma_sidorenko_k12_cherry_cauchy_schwarz_spec := by
  intro n hn d
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d (fun _ => (1 : ℝ))
  have hsq : (∑ u : Fin n, d u)^2 ≤ (∑ u : Fin n, d u ^ 2) * (n : ℝ) := by
    simpa using h
  rw [div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  convert mul_le_mul_of_nonneg_right hsq (show 0 ≤ (n : ℝ)^3 by positivity) using 1 <;> ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
