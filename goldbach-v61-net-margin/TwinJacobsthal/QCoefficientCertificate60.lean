import TwinJacobsthal.QCoefficientCertificate59

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_23700 :
    QLeadingProductBracket 1000000000000 23700 (1357628897152,1357628899787) := by
  have hc : qLeadingRoundedRun 23600 100 (1357628809759,1357628812382)=(1357628897152,1357628899787) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 23600 100 (1357628809759,1357628812382) (qLeadingProductBracket_23600)
  simpa only [hc] using h

theorem qLeadingProductBracket_23800 :
    QLeadingProductBracket 1000000000000 23800 (1357628962110,1357628964754) := by
  have hc : qLeadingRoundedRun 23700 100 (1357628897152,1357628899787)=(1357628962110,1357628964754) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 23700 100 (1357628897152,1357628899787) (qLeadingProductBracket_23700)
  simpa only [hc] using h

theorem qLeadingProductBracket_23900 :
    QLeadingProductBracket 1000000000000 23900 (1357629055172,1357629057829) := by
  have hc : qLeadingRoundedRun 23800 100 (1357628962110,1357628964754)=(1357629055172,1357629057829) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 23800 100 (1357628962110,1357628964754) (qLeadingProductBracket_23800)
  simpa only [hc] using h

theorem qLeadingProductBracket_24000 :
    QLeadingProductBracket 1000000000000 24000 (1357629119078,1357629121744) := by
  have hc : qLeadingRoundedRun 23900 100 (1357629055172,1357629057829)=(1357629119078,1357629121744) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 23900 100 (1357629055172,1357629057829) (qLeadingProductBracket_23900)
  simpa only [hc] using h

end TwinJacobsthal
