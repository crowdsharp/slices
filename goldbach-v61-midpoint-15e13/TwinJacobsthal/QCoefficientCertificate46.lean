import TwinJacobsthal.QCoefficientCertificate45

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_18100 :
    QLeadingProductBracket 1000000000000 18100 (1357623562031,1357623564103) := by
  have hc : qLeadingRoundedRun 18000 100 (1357623437126,1357623439188)=(1357623562031,1357623564103) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 18000 100 (1357623437126,1357623439188) (qLeadingProductBracket_18000)
  simpa only [hc] using h

theorem qLeadingProductBracket_18200 :
    QLeadingProductBracket 1000000000000 18200 (1357623698014,1357623700097) := by
  have hc : qLeadingRoundedRun 18100 100 (1357623562031,1357623564103)=(1357623698014,1357623700097) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 18100 100 (1357623562031,1357623564103) (qLeadingProductBracket_18100)
  simpa only [hc] using h

theorem qLeadingProductBracket_18300 :
    QLeadingProductBracket 1000000000000 18300 (1357623832569,1357623834663) := by
  have hc : qLeadingRoundedRun 18200 100 (1357623698014,1357623700097)=(1357623832569,1357623834663) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 18200 100 (1357623698014,1357623700097) (qLeadingProductBracket_18200)
  simpa only [hc] using h

theorem qLeadingProductBracket_18400 :
    QLeadingProductBracket 1000000000000 18400 (1357623965727,1357623967832) := by
  have hc : qLeadingRoundedRun 18300 100 (1357623832569,1357623834663)=(1357623965727,1357623967832) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 18300 100 (1357623832569,1357623834663) (qLeadingProductBracket_18300)
  simpa only [hc] using h

end TwinJacobsthal
