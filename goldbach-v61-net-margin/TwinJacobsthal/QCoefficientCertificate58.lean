import TwinJacobsthal.QCoefficientCertificate57

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_22900 :
    QLeadingProductBracket 1000000000000 22900 (1357628281639,1357628284192) := by
  have hc : qLeadingRoundedRun 22800 100 (1357628219206,1357628221751)=(1357628281639,1357628284192) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 22800 100 (1357628219206,1357628221751) (qLeadingProductBracket_22800)
  simpa only [hc] using h

theorem qLeadingProductBracket_23000 :
    QLeadingProductBracket 1000000000000 23000 (1357628351267,1357628353829) := by
  have hc : qLeadingRoundedRun 22900 100 (1357628281639,1357628284192)=(1357628351267,1357628353829) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 22900 100 (1357628281639,1357628284192) (qLeadingProductBracket_22900)
  simpa only [hc] using h

theorem qLeadingProductBracket_23100 :
    QLeadingProductBracket 1000000000000 23100 (1357628473948,1357628476526) := by
  have hc : qLeadingRoundedRun 23000 100 (1357628351267,1357628353829)=(1357628473948,1357628476526) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 23000 100 (1357628351267,1357628353829) (qLeadingProductBracket_23000)
  simpa only [hc] using h

theorem qLeadingProductBracket_23200 :
    QLeadingProductBracket 1000000000000 23200 (1357628534694,1357628537280) := by
  have hc : qLeadingRoundedRun 23100 100 (1357628473948,1357628476526)=(1357628534694,1357628537280) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 23100 100 (1357628473948,1357628476526) (qLeadingProductBracket_23100)
  simpa only [hc] using h

end TwinJacobsthal
