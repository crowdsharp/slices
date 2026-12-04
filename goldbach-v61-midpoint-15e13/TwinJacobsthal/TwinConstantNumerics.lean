import TwinJacobsthal.TwinProductCertificate100

namespace TwinJacobsthal
noncomputable section

theorem twinPrimePartialProduct_40000_enclosure :
    (660163243237:ℝ)/1000000000000≤twinPrimePartialProduct 40000 ∧
      twinPrimePartialProduct 40000≤(660163247436:ℝ)/1000000000000 := by
  exact twinProductBracket_divide (by norm_num) twinProductBracket_40000

/-- Certified decimals, slightly stronger than the manuscript's requested enclosure. -/
theorem twinPrimeConstant_enclosure :
    (66014673:ℝ)/100000000≤twinPrimeConstant ∧ twinPrimeConstant≤(66016325:ℝ)/100000000 := by
  have hp := twinPrimePartialProduct_40000_enclosure
  have ht := twinPrimeConstant_partial_bounds (N:=40000) (by norm_num)
  norm_num only [Nat.cast_ofNat] at ht
  constructor
  · calc
      (66014673:ℝ)/100000000 ≤ ((660163243237:ℝ)/1000000000000)*(40000-2)/(40000-1) := by norm_num
      _ ≤ twinPrimePartialProduct 40000*(40000-2)/(40000-1) := by gcongr; exact hp.1
      _ ≤ twinPrimeConstant := by
        convert ht.1 using 1
        norm_num
  · linarith [hp.2,ht.2]

theorem twinPrimeConstant_paper_enclosure :
    (66014177:ℝ)/100000000≤twinPrimeConstant ∧ twinPrimeConstant≤(66016377:ℝ)/100000000 := by
  have h := twinPrimeConstant_enclosure
  constructor <;> linarith [h.1,h.2]

theorem gContourLeadingCoefficient_enclosure :
    (6311570:ℝ)/100000000≤gContourLeadingCoefficient ∧
      gContourLeadingCoefficient≤(6311729:ℝ)/100000000 := by
  have h := twinPrimeConstant_enclosure
  have hd : 0<24*twinPrimeConstant := mul_pos (by norm_num) twinPrimeConstant_pos
  rw [gContourLeadingCoefficient_twinPrimeConstant]
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith [h.2]
  · apply (div_le_iff₀ hd).mpr
    nlinarith [h.1]

/-- The numerical interval for A₂ quoted in revised Lemma 3.2(2). -/
theorem gContourLeadingCoefficient_paper_enclosure :
    (6311565:ℝ)/100000000≤gContourLeadingCoefficient ∧
      gContourLeadingCoefficient≤(6311776:ℝ)/100000000 := by
  have h := gContourLeadingCoefficient_enclosure
  constructor <;> linarith [h.1,h.2]

end
end TwinJacobsthal
