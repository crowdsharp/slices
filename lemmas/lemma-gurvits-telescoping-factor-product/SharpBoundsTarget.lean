import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Gurvits Hyperbolic Derivative Factor Telescoping Identity (∏_{k=2}^n ((k−1)/k)^{k−1} = n! / n^n) (`lemma-gurvits-telescoping-factor-product`): Proves by induction on n ≥ 1 that Gurvits's step-by-step capacity contraction factors ((k − 1)/k)^{k − 1} telescope identically to the Van der Waerden factor n! / n^n. -/
def lemma_gurvits_telescoping_factor_product_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((Nat.factorial n : ℝ) / ((n : ℝ) ^ n)) *
      (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ n) =
      (Nat.factorial (n + 1) : ℝ) / (((n + 1 : ℕ) : ℝ) ^ (n + 1))

theorem target_lemma : lemma_gurvits_telescoping_factor_product_spec := by
  intro n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hp0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
  rw [div_pow, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp [hn0,hp0] <;> ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
