import TwinJacobsthal.QCoefficientCertificate04

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_01700 :
    QLeadingProductBracket 1000000000000 1700 (1357362869835,1357362870099) := by
  have hc : qLeadingRoundedRun 1600 100 (1357340268036,1357340268285)=(1357362869835,1357362870099) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 1600 100 (1357340268036,1357340268285) (qLeadingProductBracket_01600)
  simpa only [hc] using h

theorem qLeadingProductBracket_01800 :
    QLeadingProductBracket 1000000000000 1800 (1357378809440,1357378809716) := by
  have hc : qLeadingRoundedRun 1700 100 (1357362869835,1357362870099)=(1357378809440,1357378809716) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 1700 100 (1357362869835,1357362870099) (qLeadingProductBracket_01700)
  simpa only [hc] using h

theorem qLeadingProductBracket_01900 :
    QLeadingProductBracket 1000000000000 1900 (1357393063774,1357393064062) := by
  have hc : qLeadingRoundedRun 1800 100 (1357378809440,1357378809716)=(1357393063774,1357393064062) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 1800 100 (1357378809440,1357378809716) (qLeadingProductBracket_01800)
  simpa only [hc] using h

theorem qLeadingProductBracket_02000 :
    QLeadingProductBracket 1000000000000 2000 (1357406934362,1357406934663) := by
  have hc : qLeadingRoundedRun 1900 100 (1357393063774,1357393064062)=(1357406934362,1357406934663) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 1900 100 (1357393063774,1357393064062) (qLeadingProductBracket_01900)
  simpa only [hc] using h

end TwinJacobsthal
