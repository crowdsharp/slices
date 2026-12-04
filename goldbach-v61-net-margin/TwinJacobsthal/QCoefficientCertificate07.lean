import TwinJacobsthal.QCoefficientCertificate06

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_02500 :
    QLeadingProductBracket 1000000000000 2500 (1357459221963,1357459222328) := by
  have hc : qLeadingRoundedRun 2400 100 (1357452407288,1357452407643)=(1357459221963,1357459222328) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 2400 100 (1357452407288,1357452407643) (qLeadingProductBracket_02400)
  simpa only [hc] using h

theorem qLeadingProductBracket_02600 :
    QLeadingProductBracket 1000000000000 2600 (1357466111713,1357466112089) := by
  have hc : qLeadingRoundedRun 2500 100 (1357459221963,1357459222328)=(1357466111713,1357466112089) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 2500 100 (1357459221963,1357459222328) (qLeadingProductBracket_02500)
  simpa only [hc] using h

theorem qLeadingProductBracket_02700 :
    QLeadingProductBracket 1000000000000 2700 (1357474748010,1357474748401) := by
  have hc : qLeadingRoundedRun 2600 100 (1357466111713,1357466112089)=(1357474748010,1357474748401) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 2600 100 (1357466111713,1357466112089) (qLeadingProductBracket_02600)
  simpa only [hc] using h

theorem qLeadingProductBracket_02800 :
    QLeadingProductBracket 1000000000000 2800 (1357482301852,1357482302257) := by
  have hc : qLeadingRoundedRun 2700 100 (1357474748010,1357474748401)=(1357482301852,1357482302257) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 2700 100 (1357474748010,1357474748401) (qLeadingProductBracket_02700)
  simpa only [hc] using h

end TwinJacobsthal
