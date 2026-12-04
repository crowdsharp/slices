import TwinJacobsthal.QCoefficientCertificate64

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_25700 :
    QLeadingProductBracket 1000000000000 25700 (1357630188996,1357630191824) := by
  have hc : qLeadingRoundedRun 25600 100 (1357630114674,1357630117490)=(1357630188996,1357630191824) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 25600 100 (1357630114674,1357630117490) (qLeadingProductBracket_25600)
  simpa only [hc] using h

theorem qLeadingProductBracket_25800 :
    QLeadingProductBracket 1000000000000 25800 (1357630250406,1357630253244) := by
  have hc : qLeadingRoundedRun 25700 100 (1357630188996,1357630191824)=(1357630250406,1357630253244) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 25700 100 (1357630188996,1357630191824) (qLeadingProductBracket_25700)
  simpa only [hc] using h

theorem qLeadingProductBracket_25900 :
    QLeadingProductBracket 1000000000000 25900 (1357630299170,1357630302016) := by
  have hc : qLeadingRoundedRun 25800 100 (1357630250406,1357630253244)=(1357630299170,1357630302016) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 25800 100 (1357630250406,1357630253244) (qLeadingProductBracket_25800)
  simpa only [hc] using h

theorem qLeadingProductBracket_26000 :
    QLeadingProductBracket 1000000000000 26000 (1357630371754,1357630374612) := by
  have hc : qLeadingRoundedRun 25900 100 (1357630299170,1357630302016)=(1357630371754,1357630374612) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 25900 100 (1357630299170,1357630302016) (qLeadingProductBracket_25900)
  simpa only [hc] using h

end TwinJacobsthal
