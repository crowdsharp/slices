import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

/-- Elementary all-`x` upper bound `θ(x) ≤ C · x` for all real `x ≥ 1` (`log 4 ≈ 1.3863` elementary). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x : ℝ, 1 ≤ x →
    (∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime, Real.log (p : ℝ)) ≤ C * x

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred ((693147181 : ℝ) / 500000000) := by
  refine ⟨by norm_num, ?_⟩
  intro x hx
  have hs : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime = (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_,h⟩,hp⟩
      exact ⟨⟨Nat.zero_le _,h⟩,hp⟩
    · rintro ⟨⟨_,h⟩,hp⟩
      exact ⟨⟨hp.one_lt.le,h⟩,hp⟩
  rw [hs, ← Chebyshev.theta_eq_sum_Icc]
  have hlog : Real.log 4 ≤ (693147181 : ℝ) / 500000000 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  exact (Chebyshev.theta_le_log4_mul_x (by linarith)).trans
    (mul_le_mul_of_nonneg_right hlog (by linarith))
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
