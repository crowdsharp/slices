import TwinJacobsthal.QCoefficientCertificate100

namespace TwinJacobsthal
noncomputable section

/-- Directed integer rounding encloses the finite Euler product at 40,000. -/
theorem qLeadingPartialProduct_40000_enclosure :
    (1357635643236:ℝ)/1000000000000≤qLeadingPartialProduct 40000 ∧
      qLeadingPartialProduct 40000≤(1357635647437:ℝ)/1000000000000 := by
  exact qLeadingProductBracket_divide (by norm_num) qLeadingProductBracket_40000

/-- An entirely rational enclosure, including the proved infinite tail. -/
theorem qContourLeadingCoefficient_enclosure :
    (15084840:ℝ)/100000000≤qContourLeadingCoefficient ∧
      qContourLeadingCoefficient≤(15085973:ℝ)/100000000 := by
  have hp := qLeadingPartialProduct_40000_enclosure
  have ht := qContourLeadingCoefficient_partial_bounds (N:=40000) (by norm_num)
  norm_num only [Nat.cast_ofNat] at ht
  constructor
  · calc
      (15084840:ℝ)/100000000 ≤ ((1357635643236:ℝ)/1000000000000)/9 := by norm_num
      _ ≤ qLeadingPartialProduct 40000/9 := by gcongr; exact hp.1
      _ ≤ qContourLeadingCoefficient := ht.1
  · calc
      qContourLeadingCoefficient ≤ qLeadingPartialProduct 40000/9*((40000-1)/(40000-2))^3 := by
        convert ht.2 using 1
        norm_num
      _ ≤ ((1357635647437:ℝ)/1000000000000)/9*((40000-1)/(40000-2))^3 := by
        gcongr
        exact hp.2
      _ ≤ (15085973:ℝ)/100000000 := by norm_num

/-- The leading Q6 coefficient bound stated in Lemma 3.1(2) of the manuscript. -/
theorem qContourLeadingCoefficient_paper_upper :
    qContourLeadingCoefficient≤(15086313:ℝ)/100000000 := by
  have h := qContourLeadingCoefficient_enclosure
  linarith [h.2]

end
end TwinJacobsthal
