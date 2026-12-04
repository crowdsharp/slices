import TwinJacobsthal.QCoefficientCertificate75

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_30100 :
    QLeadingProductBracket 1000000000000 30100 (1357632426025,1357632429277) := by
  have hc : qLeadingRoundedRun 30000 100 (1357632385452,1357632388695)=(1357632426025,1357632429277) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 30000 100 (1357632385452,1357632388695) (qLeadingProductBracket_30000)
  simpa only [hc] using h

theorem qLeadingProductBracket_30200 :
    QLeadingProductBracket 1000000000000 30200 (1357632479800,1357632483064) := by
  have hc : qLeadingRoundedRun 30100 100 (1357632426025,1357632429277)=(1357632479800,1357632483064) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 30100 100 (1357632426025,1357632429277) (qLeadingProductBracket_30100)
  simpa only [hc] using h

theorem qLeadingProductBracket_30300 :
    QLeadingProductBracket 1000000000000 30300 (1357632519863,1357632523136) := by
  have hc : qLeadingRoundedRun 30200 100 (1357632479800,1357632483064)=(1357632519863,1357632523136) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 30200 100 (1357632479800,1357632483064) (qLeadingProductBracket_30200)
  simpa only [hc] using h

theorem qLeadingProductBracket_30400 :
    QLeadingProductBracket 1000000000000 30400 (1357632559669,1357632562951) := by
  have hc : qLeadingRoundedRun 30300 100 (1357632519863,1357632523136)=(1357632559669,1357632562951) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 30300 100 (1357632519863,1357632523136) (qLeadingProductBracket_30300)
  simpa only [hc] using h

end TwinJacobsthal
