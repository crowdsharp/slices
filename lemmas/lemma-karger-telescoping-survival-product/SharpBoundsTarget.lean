import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Karger Contraction Survival Telescoping Identity (∏_{k=3}^n (1 − 2/k) = 2/(n(n−1))) (`lemma-karger-telescoping-survival-product`): Proves the exact telescoping product (1/3)(2/4)(3/5)⋯((n−2)/n) = 2/(n(n−1)) governing Karger's n − 2 random edge contractions. -/
def lemma_karger_telescoping_survival_product_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∏ k ∈ Finset.Icc 3 n, (1 - 2 / (k : ℝ))) = 2 / ((n : ℝ) * ((n : ℝ) - 1))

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

theorem target_lemma : lemma_karger_telescoping_survival_product_spec := by
  exact productSurvival

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
