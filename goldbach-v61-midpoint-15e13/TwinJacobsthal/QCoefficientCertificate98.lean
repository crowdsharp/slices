import TwinJacobsthal.QCoefficientCertificate97

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_38900 :
    QLeadingProductBracket 1000000000000 38900 (1357635365758,1357635369853) := by
  have hc : qLeadingRoundedRun 38800 100 (1357635341473,1357635345559)=(1357635365758,1357635369853) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 38800 100 (1357635341473,1357635345559) (qLeadingProductBracket_38800)
  simpa only [hc] using h

theorem qLeadingProductBracket_39000 :
    QLeadingProductBracket 1000000000000 39000 (1357635392607,1357635396712) := by
  have hc : qLeadingRoundedRun 38900 100 (1357635365758,1357635369853)=(1357635392607,1357635396712) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 38900 100 (1357635365758,1357635369853) (qLeadingProductBracket_38900)
  simpa only [hc] using h

theorem qLeadingProductBracket_39100 :
    QLeadingProductBracket 1000000000000 39100 (1357635413966,1357635418079) := by
  have hc : qLeadingRoundedRun 39000 100 (1357635392607,1357635396712)=(1357635413966,1357635418079) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 39000 100 (1357635392607,1357635396712) (qLeadingProductBracket_39000)
  simpa only [hc] using h

theorem qLeadingProductBracket_39200 :
    QLeadingProductBracket 1000000000000 39200 (1357635445852,1357635449977) := by
  have hc : qLeadingRoundedRun 39100 100 (1357635413966,1357635418079)=(1357635445852,1357635449977) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 39100 100 (1357635413966,1357635418079) (qLeadingProductBracket_39100)
  simpa only [hc] using h

end TwinJacobsthal
