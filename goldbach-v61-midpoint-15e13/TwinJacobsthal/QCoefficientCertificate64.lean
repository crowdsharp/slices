import TwinJacobsthal.QCoefficientCertificate63

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_25300 :
    QLeadingProductBracket 1000000000000 25300 (1357629925782,1357629928568) := by
  have hc : qLeadingRoundedRun 25200 100 (1357629881037,1357629883816)=(1357629925782,1357629928568) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 25200 100 (1357629881037,1357629883816) (qLeadingProductBracket_25200)
  simpa only [hc] using h

theorem qLeadingProductBracket_25400 :
    QLeadingProductBracket 1000000000000 25400 (1357630001902,1357630004700) := by
  have hc : qLeadingRoundedRun 25300 100 (1357629925782,1357629928568)=(1357630001902,1357630004700) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 25300 100 (1357629925782,1357629928568) (qLeadingProductBracket_25300)
  simpa only [hc] using h

theorem qLeadingProductBracket_25500 :
    QLeadingProductBracket 1000000000000 25500 (1357630064807,1357630067615) := by
  have hc : qLeadingRoundedRun 25400 100 (1357630001902,1357630004700)=(1357630064807,1357630067615) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 25400 100 (1357630001902,1357630004700) (qLeadingProductBracket_25400)
  simpa only [hc] using h

theorem qLeadingProductBracket_25600 :
    QLeadingProductBracket 1000000000000 25600 (1357630114674,1357630117490) := by
  have hc : qLeadingRoundedRun 25500 100 (1357630064807,1357630067615)=(1357630114674,1357630117490) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 25500 100 (1357630064807,1357630067615) (qLeadingProductBracket_25500)
  simpa only [hc] using h

end TwinJacobsthal
