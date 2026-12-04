import TwinJacobsthal.QCoefficientCertificate98

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_39300 :
    QLeadingProductBracket 1000000000000 39300 (1357635469658,1357635473792) := by
  have hc : qLeadingRoundedRun 39200 100 (1357635445852,1357635449977)=(1357635469658,1357635473792) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 39200 100 (1357635445852,1357635449977) (qLeadingProductBracket_39200)
  simpa only [hc] using h

theorem qLeadingProductBracket_39400 :
    QLeadingProductBracket 1000000000000 39400 (1357635501219,1357635505365) := by
  have hc : qLeadingRoundedRun 39300 100 (1357635469658,1357635473792)=(1357635501219,1357635505365) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 39300 100 (1357635469658,1357635473792) (qLeadingProductBracket_39300)
  simpa only [hc] using h

theorem qLeadingProductBracket_39500 :
    QLeadingProductBracket 1000000000000 39500 (1357635519539,1357635523692) := by
  have hc : qLeadingRoundedRun 39400 100 (1357635501219,1357635505365)=(1357635519539,1357635523692) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 39400 100 (1357635501219,1357635505365) (qLeadingProductBracket_39400)
  simpa only [hc] using h

theorem qLeadingProductBracket_39600 :
    QLeadingProductBracket 1000000000000 39600 (1357635542984,1357635547146) := by
  have hc : qLeadingRoundedRun 39500 100 (1357635519539,1357635523692)=(1357635542984,1357635547146) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 39500 100 (1357635519539,1357635523692) (qLeadingProductBracket_39500)
  simpa only [hc] using h

end TwinJacobsthal
