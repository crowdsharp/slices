import TwinJacobsthal.QCoefficientCertificate69

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_27700 :
    QLeadingProductBracket 1000000000000 27700 (1357631283989,1357631287008) := by
  have hc : qLeadingRoundedRun 27600 100 (1357631236069,1357631239079)=(1357631283989,1357631287008) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 27600 100 (1357631236069,1357631239079) (qLeadingProductBracket_27600)
  simpa only [hc] using h

theorem qLeadingProductBracket_27800 :
    QLeadingProductBracket 1000000000000 27800 (1357631357985,1357631361018) := by
  have hc : qLeadingRoundedRun 27700 100 (1357631283989,1357631287008)=(1357631357985,1357631361018) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 27700 100 (1357631283989,1357631287008) (qLeadingProductBracket_27700)
  simpa only [hc] using h

theorem qLeadingProductBracket_27900 :
    QLeadingProductBracket 1000000000000 27900 (1357631405278,1357631408320) := by
  have hc : qLeadingRoundedRun 27800 100 (1357631357985,1357631361018)=(1357631405278,1357631408320) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 27800 100 (1357631357985,1357631361018) (qLeadingProductBracket_27800)
  simpa only [hc] using h

theorem qLeadingProductBracket_28000 :
    QLeadingProductBracket 1000000000000 28000 (1357631462633,1357631465686) := by
  have hc : qLeadingRoundedRun 27900 100 (1357631405278,1357631408320)=(1357631462633,1357631465686) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 27900 100 (1357631405278,1357631408320) (qLeadingProductBracket_27900)
  simpa only [hc] using h

end TwinJacobsthal
