import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Smyth Two-Variable Mahler Measure Prefix exp((3√3 / 4π) ∑_{k=0}^{19} ((3k+1)⁻² − (3k+2)⁻²)) ≥ C (`exp((3*sqrt(3)/(4*pi)) * sum_{k=0}^{19} (1/(3k+1)^2 - 1/(3k+2)^2)) >= C  (138/100 -> sharp 1.3813036...)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let u : ℝ := Real.exp ((3 * Real.sqrt 3 / (4 * Real.pi)) * ((Finset.Icc 0 19).sum (fun k => (1 : ℝ) / (((3 * k + 1) ^ 2 : ℕ) : ℝ) - (1 : ℝ) / (((3 * k + 2) ^ 2 : ℕ) : ℝ))))
  C ≤ u

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1381303587251487/1000000000000000) := by
  dsimp only [target_pred]
  have sum_eq : (Finset.Icc 0 19).sum (fun k => (1 : ℝ) / (((3*k+1)^2 : ℕ) : ℝ) - 1 / (((3*k+2)^2 : ℕ) : ℝ)) = 7741198975814550485303034240723100228663542879/9909243669996984308659728906141416502305920000 := by
    rw [show Finset.Icc 0 19 = Finset.range 20 by decide +kernel]
    norm_num [Finset.sum_range_succ]
  have hs : (173205080756887729/100000000000000000:ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hq : (646055363463089/2000000000000000:ℝ) ≤ 3*Real.sqrt 3/(4*Real.pi)*(7741198975814550485303034240723100228663542879/9909243669996984308659728906141416502305920000:ℝ) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (mul_pos (by norm_num) Real.pi_pos)).2
    linarith only [hs,Real.pi_lt_d20]
  rw [sum_eq]
  apply le_trans _ (Real.exp_le_exp.mpr hq)
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : 0≤(646055363463089/2000000000000000:ℝ)) 18)
  norm_num [Finset.sum_range_succ,Nat.factorial]
end SharpBounds

#print axioms SharpBounds.target_bound
