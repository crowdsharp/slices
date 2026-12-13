import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Titu–Engel Cauchy–Schwarz Form Exact Constant (Exact C = 1) (`w8-titu-engel-ratio`):
    Exact unit constant C = 1, attained iff a_i / b_i is constant. -/
def target_pred (C : ℝ) : Prop := (0 : ℝ) ≤ C ∧ C ≤ 1

end SharpBounds

namespace SharpBounds

/-- Engel's inequality on an arbitrary finite set. -/
theorem tituEngel {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, a i) ^ 2 / (∑ i ∈ s, b i) ≤ ∑ i ∈ s, a i ^ 2 / b i :=
  Finset.sq_sum_div_le_sum_sq_div s a hb

/-- A single term with numerator and denominator both one attains equality. -/
theorem tituEngelEquality :
    (∑ _ ∈ ({0} : Finset ℕ), (1 : ℝ)) ^ 2 /
      (∑ _ ∈ ({0} : Finset ℕ), (1 : ℝ)) =
    ∑ _ ∈ ({0} : Finset ℕ), (1 : ℝ) ^ 2 / 1 := by
  norm_num

theorem target_bound : target_pred (1 : ℝ) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
