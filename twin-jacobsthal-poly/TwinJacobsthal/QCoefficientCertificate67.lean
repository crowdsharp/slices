import TwinJacobsthal.QCoefficientCertificate66

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_26500 :
    QLeadingProductBracket 1000000000000 26500 (1357630667187,1357630670095) := by
  have hc : qLeadingRoundedRun 26400 100 (1357630608968,1357630611866)=(1357630667187,1357630670095) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 26400 100 (1357630608968,1357630611866) (qLeadingProductBracket_26400)
  simpa only [hc] using h

theorem qLeadingProductBracket_26600 :
    QLeadingProductBracket 1000000000000 26600 (1357630713395,1357630716311) := by
  have hc : qLeadingRoundedRun 26500 100 (1357630667187,1357630670095)=(1357630713395,1357630716311) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 26500 100 (1357630667187,1357630670095) (qLeadingProductBracket_26500)
  simpa only [hc] using h

theorem qLeadingProductBracket_26700 :
    QLeadingProductBracket 1000000000000 26700 (1357630770669,1357630773595) := by
  have hc : qLeadingRoundedRun 26600 100 (1357630713395,1357630716311)=(1357630770669,1357630773595) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 26600 100 (1357630713395,1357630716311) (qLeadingProductBracket_26600)
  simpa only [hc] using h

theorem qLeadingProductBracket_26800 :
    QLeadingProductBracket 1000000000000 26800 (1357630833347,1357630836284) := by
  have hc : qLeadingRoundedRun 26700 100 (1357630770669,1357630773595)=(1357630833347,1357630836284) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 26700 100 (1357630770669,1357630773595) (qLeadingProductBracket_26700)
  simpa only [hc] using h

end TwinJacobsthal
