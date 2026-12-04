import TwinJacobsthal.SixWheelReciprocalAsymptotic

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

def wheelLogHarmonic (r : ℝ) : ℝ :=
  ∑ n∈(contourBelow r).filter (fun n => n.Coprime 6),Real.log (n:ℝ)/(n:ℝ)

def T6HarmonicApprox (x r : ℝ) : ℝ :=
  2*(∑ n∈(contourBelow r).filter (fun n => n.Coprime 6),
    (n:ℝ)⁻¹*(Real.log (x/(n:ℝ))/3+sixWheelEulerConstant))-(wheelHarmonic r)^2

theorem T6_harmonic_approx_error {x r : ℝ} (hx : 0<x)
    (hr : 0≤r) (hrx : r≤x) (hsq : r^2=x) :
    |T6 x-T6HarmonicApprox x r|≤8*wheelCount r/x := by
  let S := (contourBelow r).filter (fun n => n.Coprime 6)
  have he : T6 x-T6HarmonicApprox x r=
      2*(∑ n∈S,(n:ℝ)⁻¹*(wheelHarmonic (x/(n:ℝ))-
        Real.log (x/(n:ℝ))/3-sixWheelEulerConstant)) := by
    rw [T6_hyperbola hr hrx hsq,T6HarmonicApprox]
    change 2*(∑ n∈S,_)-_-(2*(∑ n∈S,_)-_)=_
    rw [show 2*(∑ n∈S,(n:ℝ)⁻¹*wheelHarmonic (x/(n:ℝ)))-(wheelHarmonic r)^2-
      (2*(∑ n∈S,(n:ℝ)⁻¹*(Real.log (x/(n:ℝ))/3+sixWheelEulerConstant))-(wheelHarmonic r)^2)=
      2*((∑ n∈S,(n:ℝ)⁻¹*wheelHarmonic (x/(n:ℝ)))-
        (∑ n∈S,(n:ℝ)⁻¹*(Real.log (x/(n:ℝ))/3+sixWheelEulerConstant))) by ring,
      ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hsum : |∑ n∈S,(n:ℝ)⁻¹*(wheelHarmonic (x/(n:ℝ))-
      Real.log (x/(n:ℝ))/3-sixWheelEulerConstant)|≤(4/x)*wheelCount r := by
    calc
      _ ≤ ∑ n∈S,|(n:ℝ)⁻¹*(wheelHarmonic (x/(n:ℝ))-
          Real.log (x/(n:ℝ))/3-sixWheelEulerConstant)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n∈S,4/x := by
        apply Finset.sum_le_sum
        intro n hn
        have hn0 : (0:ℝ)<n := by
          exact_mod_cast (mem_contourBelow.mp (Finset.mem_filter.mp hn).1).1
        rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hn0.le)]
        calc
          _ ≤ (n:ℝ)⁻¹*(4/(x/(n:ℝ))) := mul_le_mul_of_nonneg_left
            (wheelHarmonic_log_error (div_pos hx hn0)) (by positivity)
          _ = 4/x := by field_simp
      _ = _ := by rw [wheelCount_eq_card]; simp [S,Finset.sum_const,nsmul_eq_mul,mul_comm]
  calc
    _ ≤ 2*((4/x)*wheelCount r) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by ring

theorem T6HarmonicApprox_eq {x : ℝ} (hx : 0<x) (r : ℝ) :
    T6HarmonicApprox x r=2*(Real.log x/3+sixWheelEulerConstant)*wheelHarmonic r-
      (2/3)*wheelLogHarmonic r-(wheelHarmonic r)^2 := by
  have he : (∑ n∈(contourBelow r).filter (fun n => n.Coprime 6),
      (n:ℝ)⁻¹*(Real.log (x/(n:ℝ))/3+sixWheelEulerConstant))=
      (Real.log x/3+sixWheelEulerConstant)*wheelHarmonic r-wheelLogHarmonic r/3 := by
    rw [wheelHarmonic_eq_sum,wheelLogHarmonic,Finset.mul_sum,Finset.sum_div,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : (0:ℝ)<n := by
      exact_mod_cast (mem_contourBelow.mp (Finset.mem_filter.mp hn).1).1
    rw [Real.log_div hx.ne' hn0.ne']
    ring
  unfold T6HarmonicApprox
  rw [he]
  ring

/-- A finite logarithmic sum encloses the T6 constant without summing to r². -/
theorem T6EulerConstant_hyperbola_enclosure {r : ℝ} (hr : 1≤r) :
    |T6EulerConstant-(2*(Real.log (r^2)/3+sixWheelEulerConstant)*wheelHarmonic r-
      (2/3)*wheelLogHarmonic r-(wheelHarmonic r)^2-T6LogPolynomial (r^2))|≤
        (44/3)/r+8*wheelCount r/r^2 := by
  have hr0 : 0<r := by linarith
  have hx : 1≤r^2 := by nlinarith
  have h := T6_constant_enclosure hx
  rw [Real.sqrt_sq hr0.le] at h
  have ha := T6_harmonic_approx_error (x:=r^2) (r:=r) (sq_pos_of_pos hr0)
    hr0.le (by nlinarith) rfl
  rw [T6HarmonicApprox_eq (sq_pos_of_pos hr0)] at ha
  have hab := abs_add (T6EulerConstant-(T6 (r^2)-T6LogPolynomial (r^2)))
    (T6 (r^2)-(2*(Real.log (r^2)/3+sixWheelEulerConstant)*wheelHarmonic r-
      (2/3)*wheelLogHarmonic r-(wheelHarmonic r)^2))
  have he : T6EulerConstant-(T6 (r^2)-T6LogPolynomial (r^2))+
      (T6 (r^2)-(2*(Real.log (r^2)/3+sixWheelEulerConstant)*wheelHarmonic r-
        (2/3)*wheelLogHarmonic r-(wheelHarmonic r)^2))=
      T6EulerConstant-(2*(Real.log (r^2)/3+sixWheelEulerConstant)*wheelHarmonic r-
        (2/3)*wheelLogHarmonic r-(wheelHarmonic r)^2-T6LogPolynomial (r^2)) := by ring
  rw [he] at hab
  linarith

end
end TwinJacobsthal
