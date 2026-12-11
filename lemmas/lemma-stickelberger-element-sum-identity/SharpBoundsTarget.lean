import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Cyclotomic Stickelberger Fraction Sum Identity (∑_{a=1}^{p−1} a / p = (p − 1) / 2) (`lemma-stickelberger-element-sum-identity`):
    Computes the exact augmentation (degree) of the classical cyclotomic Stickelberger element θ_p = ∑_{a=1}^{p-1} (a/p) σ_a^{-1}. -/
def lemma_stickelberger_element_sum_identity_spec : Prop :=
  ∀ p : ℕ, 1 ≤ p →
    (∑ a ∈ Finset.Icc 1 (p - 1), (a : ℝ) / (p : ℝ)) = ((p : ℝ) - 1) / 2

theorem target_lemma : lemma_stickelberger_element_sum_identity_spec := by
  have tri (n : ℕ) : (∑ a ∈ Finset.Icc 1 n, (a : ℝ)) = (n:ℝ)*((n:ℝ)+1)/2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.cast_succ]
      ring
  have sumEq (p : ℕ) (hp : 1 ≤ p) :
      (∑ a ∈ Finset.Icc 1 (p - 1), (a : ℝ) / (p : ℝ)) = ((p:ℝ)-1)/2 := by
    have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    rw [← Finset.sum_div, tri, Nat.cast_sub hp, Nat.cast_one]
    field_simp <;> ring
  exact sumEq

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
