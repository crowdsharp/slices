import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Pila–Wilkie Transcendental Rational-Point Exponent Infimum (inf α = C = 0) (`pila-wilkie-transcendental-exponent`):
    Exact subpolynomial exponent infimum 0 in the Pila–Wilkie counting theorem. -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 1 ≤ d ∧ (1 : ℝ) / (d : ℝ) < C + ε

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (0) := by
  refine ⟨le_rfl, ?_⟩
  intro ε he
  rw [zero_add]
  obtain ⟨d, hd⟩ := exists_nat_gt (max (1:ℝ) (1/ε))
  have hd1 := (le_max_left (1:ℝ) (1/ε)).trans_lt hd
  have hd2 := (le_max_right (1:ℝ) (1/ε)).trans_lt hd
  refine ⟨d, by exact_mod_cast hd1.le, ?_⟩
  apply (div_lt_iff₀ (zero_lt_one.trans hd1)).2
  simpa only [mul_comm] using (div_lt_iff₀ he).1 hd2
end SharpBounds

#print axioms SharpBounds.target_bound
