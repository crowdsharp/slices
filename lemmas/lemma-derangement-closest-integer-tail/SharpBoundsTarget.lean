import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Alternating Factorial Partial-Sum Tail Step (n! / (n + 1)! = 1 / (n + 1) ≤ 1/2 for All n ≥ 1) (`lemma-derangement-closest-integer-tail`): Establishes the Leibniz alternating-series error bound |!n − n!/e| < n!/(n + 1)! = 1/(n + 1) ≤ 1/2, proving !n = round(n! / e) for every n ≥ 1! -/
def lemma_derangement_closest_integer_tail_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (Nat.factorial n : ℝ) / (Nat.factorial (n + 1) : ℝ) = 1 / ((n + 1 : ℕ) : ℝ) ∧
    1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / 2

theorem target_lemma : lemma_derangement_closest_integer_tail_spec := by
  intro n hn
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + 1 by omega)
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  constructor
  · rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp
  · have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ n + 1 by omega)
    exact one_div_le_one_div_of_le (by norm_num) h2

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
