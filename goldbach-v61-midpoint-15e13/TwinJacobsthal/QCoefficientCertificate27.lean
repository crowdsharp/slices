import TwinJacobsthal.QCoefficientCertificate26

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_10500 :
    QLeadingProductBracket 1000000000000 10500 (1357606618344,1357606619626) := by
  have hc : qLeadingRoundedRun 10400 100 (1357606245958,1357606247230)=(1357606618344,1357606619626) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 10400 100 (1357606245958,1357606247230) (qLeadingProductBracket_10400)
  simpa only [hc] using h

theorem qLeadingProductBracket_10600 :
    QLeadingProductBracket 1000000000000 10600 (1357606911202,1357606912492) := by
  have hc : qLeadingRoundedRun 10500 100 (1357606618344,1357606619626)=(1357606911202,1357606912492) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 10500 100 (1357606618344,1357606619626) (qLeadingProductBracket_10500)
  simpa only [hc] using h

theorem qLeadingProductBracket_10700 :
    QLeadingProductBracket 1000000000000 10700 (1357607342579,1357607343881) := by
  have hc : qLeadingRoundedRun 10600 100 (1357606911202,1357606912492)=(1357607342579,1357607343881) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 10600 100 (1357606911202,1357606912492) (qLeadingProductBracket_10600)
  simpa only [hc] using h

theorem qLeadingProductBracket_10800 :
    QLeadingProductBracket 1000000000000 10800 (1357607730370,1357607731683) := by
  have hc : qLeadingRoundedRun 10700 100 (1357607342579,1357607343881)=(1357607730370,1357607731683) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 10700 100 (1357607342579,1357607343881) (qLeadingProductBracket_10700)
  simpa only [hc] using h

end TwinJacobsthal
