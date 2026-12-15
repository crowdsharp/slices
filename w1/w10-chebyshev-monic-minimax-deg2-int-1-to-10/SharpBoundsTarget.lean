import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-chebyshev-monic-minimax-deg2-int-1-to-10` — Approximation Theory · Chebyshev Equioscillation):
    Chebyshev Monic Degree-2 Uniform Minimax Deviation on [1, 10].
    P. L. Chebyshev's (1854) exact monic degree-2 minimax uniform norm 2((b−a)/4)^2 = 81/8 on [1, 10], improving midpoint Taylor centering ((b−a)/2)^2 = 81/4 by 2×. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∃ c : Fin 2 → ℝ,
    ∀ x : ℝ, (1 : ℝ) ≤ x → x ≤ (10 : ℝ) →
      |x ^ 2 + (∑ k : Fin 2, c k * x ^ (k : ℕ))| ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (81/8 : ℝ) := by
  let c : Fin 2 → ℝ := ![161/8, (-11 : ℝ)]
  refine ⟨by norm_num, c, ?_⟩
  intro x hlo hhi
  have bound := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  rw [abs_le]
  norm_num [c, Fin.sum_univ_two]
  constructor
  · nlinarith only [sq_nonneg (x - (11/2 : ℝ))]
  · nlinarith only [bound]

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (81/8 : ℝ) ≤ C := by
  obtain ⟨_, c, hc⟩ := h
  have hleft := (abs_le.mp (hc 1 (by norm_num) (by norm_num))).2
  have hmid := (abs_le.mp (hc (11/2) (by norm_num) (by norm_num))).1
  have hright := (abs_le.mp (hc 10 (by norm_num) (by norm_num))).2
  norm_num [Fin.sum_univ_two] at hleft hmid hright
  linarith only [hleft, hmid, hright]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
