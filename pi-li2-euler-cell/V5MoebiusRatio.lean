import V5MoebiusConstants
set_option autoImplicit false
namespace JacobsthalFormal.V5Transfer
noncomputable section

theorem aMoeb_pos : 0 < aMoeb := by
  have hc := cMoeb_pos
  have he := eMoeb_pos
  have hl : 0 ≤ Real.log (4:ℝ) := Real.log_nonneg (by norm_num)
  have hf : 0 < (Nat.factorial 16:ℝ) := by exact_mod_cast Nat.factorial_pos 16
  unfold aMoeb
  positivity

theorem CMoeb_pos : 0 < CMoeb := by
  have ha := aMoeb_pos
  unfold CMoeb
  positivity

/-- The requested quotient comparison, using the certified positive denominator. -/
theorem pass06_div_CMoeb_gt_4931_42 :
    (493142/100:ℝ) < primeThetaLogDecayConstantSharp/CMoeb :=
  (lt_div_iff₀ CMoeb_pos).mpr pass06_reduction_over_4931_42

end
end JacobsthalFormal.V5Transfer
