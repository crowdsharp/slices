import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Misra–Gries k-Counter Heavy-Hitter Error Numerator (`misra-gries-error-factor`):
    Exact sharp additive-error constant C = 1 in Misra–Gries k-counter heavy hitters. -/
def MisraGriesErrorFactorBound (C : ℝ) : Prop :=
  ∀ (U k D : ℕ) (f r d : Fin U → ℕ),
    (∀ i : Fin U, d i ≤ D ∧ r i + d i = f i) →
    (∑ i : Fin U, r i) + (k + 1) * D = (∑ i : Fin U, f i) →
    ∀ i : Fin U, ((f i : ℝ) - (r i : ℝ)) ≤ (C / ((k : ℝ) + 1)) * (∑ j : Fin U, (f j : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : MisraGriesErrorFactorBound (1) := by
  intro U k D f r d h ht i
  have hh : (k+1)*(f i-r i) ≤ ∑ j, f j := by
    obtain ⟨hd,he⟩ := h i
    rw [show f i-r i=d i by omega,←ht]
    exact (Nat.mul_le_mul_left _ hd).trans (Nat.le_add_left _ _)
  have hr : r i ≤ f i := by have := (h i).2; omega
  rw [one_div_mul_eq_div]
  apply (le_div_iff₀ (by positivity)).2
  rw [mul_comm]
  exact_mod_cast (show ((k:ℝ)+1)*((f i:ℝ)-(r i:ℝ)) ≤ ∑ j, (f j:ℝ) by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hr,Nat.cast_sum] using
      (show (((k+1)*(f i-r i):ℕ):ℝ) ≤ ((∑ j, f j : ℕ):ℝ) by exact_mod_cast hh))
end SharpBounds

#print axioms SharpBounds.target_bound
