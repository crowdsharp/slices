import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Classical Stickelberger Augmentation Slope (aug(θ_p) / (p − 1) = C = 1/2) (`stickelberger-cyclotomic-denom-cap`):
    Exact normalization slope 1/2 of the cyclotomic Stickelberger augmentation (p−1)/2. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ p : ℕ, 2 ≤ p →
    C ≤ (∑ a ∈ Finset.Icc 1 (p - 1), (a : ℝ) / (p : ℝ)) / ((p : ℝ) - 1)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1 / 2) := by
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
  refine ⟨by norm_num, ?_⟩
  intro p hp
  rw [sumEq p (by omega)]
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hn : (p:ℝ)-1 ≠ 0 := (sub_pos.mpr (one_lt_two.trans_le hp')).ne'
  apply le_of_eq
  field_simp <;> ring
end SharpBounds

#print axioms SharpBounds.target_bound
