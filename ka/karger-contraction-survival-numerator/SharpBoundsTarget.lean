import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Karger Full Contraction Min-Cut Survival Probability Numerator (≥ C / (n(n−1))) (`karger-contraction-survival-numerator`):
    Exact sharp constant C = 2 in Karger's 2/(n(n−1)) contraction survival lower bound. -/
def KargerContractionSurvivalNumeratorBound (C : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    C ≤ (n : ℝ) * ((n : ℝ) - 1) * (∏ k ∈ Finset.Icc 3 n, (1 - 2 / (k : ℝ)))

end SharpBounds

namespace SharpBounds
private theorem productSurvival (n : ℕ) (hn : 2≤n) :
    (∏ k ∈ Finset.Icc 3 n, (1-2/(k:ℝ))) = 2/((n:ℝ)*((n:ℝ)-1)) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.prod_Icc_succ_top (by omega) _,ih]
    push_cast
    have hp : (2:ℝ)≤n := by exact_mod_cast hn
    have h1 : (n:ℝ)≠0 := by linarith
    have h2 : (n:ℝ)-1≠0 := by linarith
    have h3 : (n:ℝ)+1≠0 := by linarith
    rw [show (n:ℝ)+1-1=n by ring]
    field_simp
    <;> ring

theorem target_bound : KargerContractionSurvivalNumeratorBound (2) := by
  intro n hn
  rw [productSurvival n hn]
  have hp : (2:ℝ)≤n := by exact_mod_cast hn
  have ha : (n:ℝ)*((n:ℝ)-1)≠0 := mul_ne_zero (by linarith) (by linarith)
  rw [mul_div_cancel₀ _ ha]
end SharpBounds

#print axioms SharpBounds.target_bound
