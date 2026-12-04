import TwinJacobsthal.FiniteHyperbola
import TwinJacobsthal.SixWheelConvolution

open scoped BigOperators
open ArithmeticFunction
namespace TwinJacobsthal
noncomputable section

theorem sum_wheelUnit (s : Finset ℕ) (F : ℕ→ℝ) :
    (∑ n∈s,wheelUnit n*F n)=∑ n∈s.filter (fun n => n.Coprime 6),F n := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  rw [wheelUnit_apply]
  split_ifs <;> simp

theorem sum_wheelReciprocal (s : Finset ℕ) (F : ℕ→ℝ) :
    (∑ n∈s,wheelReciprocal n*F n)=
      ∑ n∈s.filter (fun n => n.Coprime 6),(n:ℝ)⁻¹*F n := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  rw [wheelReciprocal_apply]
  split_ifs <;> simp

theorem D6_hyperbola {x r : ℝ} (hr : 0≤r) (hrx : r≤x) (hsq : r^2=x) :
    D6 x=2*(∑ n∈(contourBelow r).filter (fun n => n.Coprime 6),
      wheelCount (x/(n:ℝ)))-(wheelCount r)^2 := by
  have h := contourSum_hyperbola wheelUnit hr hrx hsq
  rw [wheelUnit_square] at h
  change D6 x=2*(∑ n∈contourBelow r,wheelUnit n*wheelCount (x/(n:ℝ)))-
    (wheelCount r)^2 at h
  rw [sum_wheelUnit] at h
  exact h

theorem T6_hyperbola {x r : ℝ} (hr : 0≤r) (hrx : r≤x) (hsq : r^2=x) :
    T6 x=2*(∑ n∈(contourBelow r).filter (fun n => n.Coprime 6),
      (n:ℝ)⁻¹*wheelHarmonic (x/(n:ℝ)))-(wheelHarmonic r)^2 := by
  have h := contourSum_hyperbola wheelReciprocal hr hrx hsq
  rw [wheelReciprocal_square] at h
  change T6 x=2*(∑ n∈contourBelow r,wheelReciprocal n*wheelHarmonic (x/(n:ℝ)))-
    (wheelHarmonic r)^2 at h
  rw [sum_wheelReciprocal] at h
  exact h

theorem D6_hyperbola_sqrt {x : ℝ} (hx : 1≤x) :
    D6 x=2*(∑ n∈(contourBelow (Real.sqrt x)).filter (fun n => n.Coprime 6),
      wheelCount (x/(n:ℝ)))-(wheelCount (Real.sqrt x))^2 := by
  have hs := Real.sq_sqrt (show 0≤x by linarith)
  have hr := Real.sqrt_nonneg x
  exact D6_hyperbola hr (by nlinarith) hs

theorem T6_hyperbola_sqrt {x : ℝ} (hx : 1≤x) :
    T6 x=2*(∑ n∈(contourBelow (Real.sqrt x)).filter (fun n => n.Coprime 6),
      (n:ℝ)⁻¹*wheelHarmonic (x/(n:ℝ)))-(wheelHarmonic (Real.sqrt x))^2 := by
  have hs := Real.sq_sqrt (show 0≤x by linarith)
  have hr := Real.sqrt_nonneg x
  exact T6_hyperbola hr (by nlinarith) hs

/-- Summing the uniform wheel-count discrepancy introduces only a linear count error. -/
theorem wheelCount_sum_error {x r : ℝ} (hx : 0≤x) :
    |(∑ n∈(contourBelow r).filter (fun n => n.Coprime 6),wheelCount (x/(n:ℝ)))-
      (x/3)*wheelHarmonic r|≤(2/3)*wheelCount r := by
  let S := (contourBelow r).filter (fun n => n.Coprime 6)
  have he : (∑ n∈S,wheelCount (x/(n:ℝ)))-(x/3)*wheelHarmonic r=
      ∑ n∈S,(wheelCount (x/(n:ℝ))-(x/(n:ℝ))/3) := by
    rw [wheelHarmonic_eq_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only
    ring
  change |(∑ n∈S,wheelCount (x/(n:ℝ)))-(x/3)*wheelHarmonic r|≤_
  rw [he]
  calc
    _ ≤ ∑ n∈S,|wheelCount (x/(n:ℝ))-(x/(n:ℝ))/3| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n∈S,(2/3:ℝ) := Finset.sum_le_sum (fun n _ =>
      wheelCount_abs_error (div_nonneg hx (Nat.cast_nonneg n)))
    _ = (2/3)*wheelCount r := by
      rw [wheelCount_eq_card]
      simp [S,Finset.sum_const,nsmul_eq_mul,mul_comm]

/-- First explicit hyperbola error bound, retaining the exact small-square correction. -/
theorem D6_hyperbola_error {x r : ℝ} (hr : 0≤r) (hrx : r≤x) (hsq : r^2=x) :
    |D6 x-(2*x/3)*wheelHarmonic r+(wheelCount r)^2|≤(4/3)*wheelCount r := by
  have h := wheelCount_sum_error (r:=r) (show 0≤x by nlinarith)
  rw [D6_hyperbola hr hrx hsq]
  have he : 2*(∑ n∈(contourBelow r).filter (fun n => n.Coprime 6),
      wheelCount (x/(n:ℝ)))-(wheelCount r)^2-(2*x/3)*wheelHarmonic r+(wheelCount r)^2=
      2*((∑ n∈(contourBelow r).filter (fun n => n.Coprime 6),
        wheelCount (x/(n:ℝ)))-(x/3)*wheelHarmonic r) := by ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

/-- Replacing the small-square count by its main term costs another controlled error. -/
theorem wheelCount_square_error {r : ℝ} (hr : 0≤r) :
    |(wheelCount r)^2-r^2/9|≤(4/9)*r+4/9 := by
  have h := wheelCount_abs_error hr
  have hn := wheelCount_nonneg r
  have hu := wheelCount_le hr
  have he : (wheelCount r)^2-r^2/9=(wheelCount r-r/3)*(wheelCount r+r/3) := by ring
  rw [he,abs_mul,abs_of_nonneg (by linarith : 0≤wheelCount r+r/3)]
  have hm := mul_le_mul_of_nonneg_right h (show 0≤wheelCount r+r/3 by linarith)
  linarith

/-- An explicit O(sqrt(x)) reduction to the six-wheel harmonic sum. -/
theorem D6_harmonic_error {x r : ℝ} (hr : 0≤r) (hrx : r≤x) (hsq : r^2=x) :
    |D6 x-(2*x/3)*wheelHarmonic r+x/9|≤(8/9)*r+4/3 := by
  have h := D6_hyperbola_error hr hrx hsq
  have hs := wheelCount_square_error hr
  have hu := wheelCount_le hr
  have he : D6 x-(2*x/3)*wheelHarmonic r+x/9=
      (D6 x-(2*x/3)*wheelHarmonic r+(wheelCount r)^2)-((wheelCount r)^2-r^2/9) := by
    rw [hsq]; ring
  rw [he]
  calc
    _ ≤ |D6 x-(2*x/3)*wheelHarmonic r+(wheelCount r)^2|+
      |(wheelCount r)^2-r^2/9| := abs_sub _ _
    _ ≤ (8/9)*r+4/3 := by linarith

theorem D6_harmonic_error_sqrt {x : ℝ} (hx : 1≤x) :
    |D6 x-(2*x/3)*wheelHarmonic (Real.sqrt x)+x/9|≤(8/9)*Real.sqrt x+4/3 := by
  have hs := Real.sq_sqrt (show 0≤x by linarith)
  have hr := Real.sqrt_nonneg x
  exact D6_harmonic_error hr (by nlinarith) hs

end
end TwinJacobsthal
