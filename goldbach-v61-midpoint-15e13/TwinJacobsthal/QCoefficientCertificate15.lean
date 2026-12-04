import TwinJacobsthal.QCoefficientCertificate14

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_05700 :
    QLeadingProductBracket 1000000000000 5700 (1357570125049,1357570125797) := by
  have hc : qLeadingRoundedRun 5600 100 (1357568598530,1357568599266)=(1357570125049,1357570125797) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 5600 100 (1357568598530,1357568599266) (qLeadingProductBracket_05600)
  simpa only [hc] using h

theorem qLeadingProductBracket_05800 :
    QLeadingProductBracket 1000000000000 5800 (1357571359167,1357571359925) := by
  have hc : qLeadingRoundedRun 5700 100 (1357570125049,1357570125797)=(1357571359167,1357571359925) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 5700 100 (1357570125049,1357570125797) (qLeadingProductBracket_05700)
  simpa only [hc] using h

theorem qLeadingProductBracket_05900 :
    QLeadingProductBracket 1000000000000 5900 (1357573265160,1357573265934) := by
  have hc : qLeadingRoundedRun 5800 100 (1357571359167,1357571359925)=(1357573265160,1357573265934) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 5800 100 (1357571359167,1357571359925) (qLeadingProductBracket_05800)
  simpa only [hc] using h

theorem qLeadingProductBracket_06000 :
    QLeadingProductBracket 1000000000000 6000 (1357574072018,1357574072799) := by
  have hc : qLeadingRoundedRun 5900 100 (1357573265160,1357573265934)=(1357574072018,1357574072799) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 5900 100 (1357573265160,1357573265934) (qLeadingProductBracket_05900)
  simpa only [hc] using h

end TwinJacobsthal
