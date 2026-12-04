import TwinJacobsthal.SixWheelAnalyticLimits

namespace TwinJacobsthal
noncomputable section

theorem strictHarmonic_nat_succ (N : ℕ) :
    strictHarmonic ((N+1:ℕ):ℝ)=(harmonic N:ℝ) := by
  rw [strictHarmonic_eq_harmonic,Nat.ceil_natCast,Nat.add_sub_cancel]

/-- Nonintegral cutoffs and the jump immediately after one. -/
theorem strictHarmonic_initial_values :
    strictHarmonic (1/2)=0 ∧ strictHarmonic 1=0 ∧
      strictHarmonic (3/2)=1 ∧ strictHarmonic 2=1 := by
  have h : ⌈(3/2:ℝ)⌉₊=2 := (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)
  norm_num [strictHarmonic_eq_harmonic,h,harmonic,Finset.sum_range_succ]

theorem wheelHarmonic_eq_harmonic_ceils (x : ℝ) :
    wheelHarmonic x=(harmonic (⌈x⌉₊-1):ℝ)-
      (2:ℝ)⁻¹*(harmonic (⌈x/2⌉₊-1):ℝ)-
      (3:ℝ)⁻¹*(harmonic (⌈x/3⌉₊-1):ℝ)+
      (6:ℝ)⁻¹*(harmonic (⌈x/6⌉₊-1):ℝ) := by
  simp only [wheelHarmonic_inclusion_exclusion,strictHarmonic_eq_harmonic]

theorem wheelHarmonic_nat_succ (N : ℕ) :
    wheelHarmonic ((N+1:ℕ):ℝ)=wheelHarmonic (N:ℝ)+
      if N.Coprime 6 then (N:ℝ)⁻¹ else 0 := by
  exact (contourSum_nat_succ wheelReciprocal N).trans
    (congrArg (fun y : ℝ => wheelHarmonic (N:ℝ)+y) (wheelReciprocal_apply N))

/-- Five and seven are excluded exactly at their integer cutoffs. -/
theorem wheelHarmonic_boundary_values :
    wheelHarmonic 1=0 ∧ wheelHarmonic 5=1 ∧ wheelHarmonic (11/2)=6/5 ∧
      wheelHarmonic 6=6/5 ∧ wheelHarmonic 7=6/5 ∧ wheelHarmonic 8=47/35 := by
  have h : ⌈(11/2:ℝ)⌉₊=6 := (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)
  norm_num [wheelHarmonic,contourSum,contourBelow,h,wheelReciprocal_apply,
    Finset.sum_filter,Finset.sum_range_succ,coprime_six_iff_remainders]

end
end TwinJacobsthal
