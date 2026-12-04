import TwinJacobsthal.QCoefficientCertificate65

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_26100 :
    QLeadingProductBracket 1000000000000 26100 (1357630419791,1357630422657) := by
  have hc : qLeadingRoundedRun 26000 100 (1357630371754,1357630374612)=(1357630419791,1357630422657) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 26000 100 (1357630371754,1357630374612) (qLeadingProductBracket_26000)
  simpa only [hc] using h

theorem qLeadingProductBracket_26200 :
    QLeadingProductBracket 1000000000000 26200 (1357630485316,1357630488193) := by
  have hc : qLeadingRoundedRun 26100 100 (1357630419791,1357630422657)=(1357630485316,1357630488193) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 26100 100 (1357630419791,1357630422657) (qLeadingProductBracket_26100)
  simpa only [hc] using h

theorem qLeadingProductBracket_26300 :
    QLeadingProductBracket 1000000000000 26300 (1357630550328,1357630553216) := by
  have hc : qLeadingRoundedRun 26200 100 (1357630485316,1357630488193)=(1357630550328,1357630553216) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 26200 100 (1357630485316,1357630488193) (qLeadingProductBracket_26200)
  simpa only [hc] using h

theorem qLeadingProductBracket_26400 :
    QLeadingProductBracket 1000000000000 26400 (1357630608968,1357630611866) := by
  have hc : qLeadingRoundedRun 26300 100 (1357630550328,1357630553216)=(1357630608968,1357630611866) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 26300 100 (1357630550328,1357630553216) (qLeadingProductBracket_26300)
  simpa only [hc] using h

end TwinJacobsthal
