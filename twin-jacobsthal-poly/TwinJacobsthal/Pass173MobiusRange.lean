import TwinJacobsthal.Pass168MobiusData
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace TwinJacobsthal.Pass173
open scoped BigOperators
open Pass168
noncomputable section

private theorem coeff_caps :
    (∑ d ∈ Finset.Icc 1 155, max (mobCoeff d) 0) ≤ (46:ℚ) ∧
    (∑ d ∈ Finset.Icc 1 155, max (-mobCoeff d) 0) ≤ (48023/1000:ℚ) := by
  decide +kernel

private theorem cast_nat_div_bounds (u : ℕ) {d : ℕ} (hd : 0 < d) :
    0 ≤ (u:ℚ)/d - (u/d:ℕ) ∧ (u:ℚ)/d - (u/d:ℕ) ≤ 1 := by
  have hdQ : (0:ℚ)<d := Nat.cast_pos.mpr hd
  have hlo : ((u/d:ℕ):ℚ) ≤ (u:ℚ)/d := by
    exact (le_div_iff₀ hdQ).mpr (by exact_mod_cast Nat.div_mul_le_self u d)
  have hhi : (u:ℚ)/d ≤ ((u/d:ℕ):ℚ)+1 := by
    apply (div_le_iff₀ hdQ).mpr
    have h : u < (u/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    exact_mod_cast h.le
  exact ⟨sub_nonneg.mpr hlo, sub_le_iff_le_add.mpr (by simpa [add_comm] using hhi)⟩

/-- The zero harmonic sum controls the Möbius step at every quotient,
including those beyond the end of the checked band table. -/
theorem mobius_step_range (u : ℕ) :
    (-46:ℚ) ≤ (∑ d ∈ Finset.Icc 1 155, mobCoeff d * (u/d:ℕ)) ∧
    (∑ d ∈ Finset.Icc 1 155, mobCoeff d * (u/d:ℕ)) ≤ (48023/1000:ℚ) := by
  let D := Finset.Icc 1 155
  let frac (d : ℕ) : ℚ := (u:ℚ)/d - (u/d:ℕ)
  have hRewrite :
      (∑ d ∈ D, mobCoeff d * (u/d:ℕ)) = ∑ d ∈ D, -mobCoeff d * frac d := by
    simp_rw [show ∀ d : ℕ, -mobCoeff d * frac d =
      mobCoeff d * (u/d:ℕ) - mobCoeff d * ((u:ℚ)/d) by intro d; dsimp [frac]; ring]
    rw [Finset.sum_sub_distrib]
    have hz : (∑ d ∈ D, mobCoeff d * ((u:ℚ)/d)) = 0 := by
      simp_rw [show ∀ d : ℕ, mobCoeff d * ((u:ℚ)/d) = (u:ℚ)*(mobCoeff d/d) by
        intro d; ring]
      rw [← Finset.mul_sum, show (∑ d ∈ D, mobCoeff d/(d:ℚ)) = 0 from
        mobCoeff_harmonic_zero, mul_zero]
    rw [hz, sub_zero]
  change (-46:ℚ) ≤ (∑ d ∈ D, mobCoeff d * (u/d:ℕ)) ∧ _
  rw [hRewrite]
  have hpoint (d : ℕ) (hd : d ∈ D) :
      -max (mobCoeff d) 0 ≤ -mobCoeff d * frac d ∧
        -mobCoeff d * frac d ≤ max (-mobCoeff d) 0 := by
    obtain ⟨ha,hb⟩ := cast_nat_div_bounds u ((Finset.mem_Icc.mp hd).1)
    change 0 ≤ frac d at ha
    change frac d ≤ 1 at hb
    by_cases h : 0 ≤ mobCoeff d
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      exact ⟨by simpa using mul_le_mul_of_nonpos_left hb (neg_nonpos.mpr h),
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) ha⟩
    · have hc := (le_of_not_ge h : mobCoeff d ≤ 0)
      rw [max_eq_right hc, max_eq_left (neg_nonneg.mpr hc),neg_zero]
      exact ⟨mul_nonneg (neg_nonneg.mpr hc) ha,
        by simpa using mul_le_mul_of_nonneg_left hb (neg_nonneg.mpr hc)⟩
  have hlo := Finset.sum_le_sum (fun d hd => (hpoint d hd).1)
  have hhi := Finset.sum_le_sum (fun d hd => (hpoint d hd).2)
  rw [Finset.sum_neg_distrib] at hlo
  exact ⟨(neg_le_neg coeff_caps.1).trans hlo, hhi.trans coeff_caps.2⟩

end
end TwinJacobsthal.Pass173
