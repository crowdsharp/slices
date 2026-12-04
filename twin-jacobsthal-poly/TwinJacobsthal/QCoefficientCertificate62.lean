import TwinJacobsthal.QCoefficientCertificate61

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_24500 :
    QLeadingProductBracket 1000000000000 24500 (1357629466065,1357629468781) := by
  have hc : qLeadingRoundedRun 24400 100 (1357629397916,1357629400622)=(1357629466065,1357629468781) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 24400 100 (1357629397916,1357629400622) (qLeadingProductBracket_24400)
  simpa only [hc] using h

theorem qLeadingProductBracket_24600 :
    QLeadingProductBracket 1000000000000 24600 (1357629520154,1357629522878) := by
  have hc : qLeadingRoundedRun 24500 100 (1357629466065,1357629468781)=(1357629520154,1357629522878) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 24500 100 (1357629466065,1357629468781) (qLeadingProductBracket_24500)
  simpa only [hc] using h

theorem qLeadingProductBracket_24700 :
    QLeadingProductBracket 1000000000000 24700 (1357629580427,1357629583160) := by
  have hc : qLeadingRoundedRun 24600 100 (1357629520154,1357629522878)=(1357629580427,1357629583160) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 24600 100 (1357629520154,1357629522878) (qLeadingProductBracket_24600)
  simpa only [hc] using h

theorem qLeadingProductBracket_24800 :
    QLeadingProductBracket 1000000000000 24800 (1357629633566,1357629636307) := by
  have hc : qLeadingRoundedRun 24700 100 (1357629580427,1357629583160)=(1357629633566,1357629636307) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 24700 100 (1357629580427,1357629583160) (qLeadingProductBracket_24700)
  simpa only [hc] using h

end TwinJacobsthal
