import TwinJacobsthal.QCoefficientCertificate08

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_03300 :
    QLeadingProductBracket 1000000000000 3300 (1357507121436,1357507121897) := by
  have hc : qLeadingRoundedRun 3200 100 (1357502859131,1357502859581)=(1357507121436,1357507121897) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 3200 100 (1357502859131,1357502859581) (qLeadingProductBracket_03200)
  simpa only [hc] using h

theorem qLeadingProductBracket_03400 :
    QLeadingProductBracket 1000000000000 3400 (1357512587234,1357512587710) := by
  have hc : qLeadingRoundedRun 3300 100 (1357507121436,1357507121897)=(1357512587234,1357512587710) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 3300 100 (1357507121436,1357507121897) (qLeadingProductBracket_03300)
  simpa only [hc] using h

theorem qLeadingProductBracket_03500 :
    QLeadingProductBracket 1000000000000 3500 (1357516340735,1357516341222) := by
  have hc : qLeadingRoundedRun 3400 100 (1357512587234,1357512587710)=(1357516340735,1357516341222) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 3400 100 (1357512587234,1357512587710) (qLeadingProductBracket_03400)
  simpa only [hc] using h

theorem qLeadingProductBracket_03600 :
    QLeadingProductBracket 1000000000000 3600 (1357520868584,1357520869085) := by
  have hc : qLeadingRoundedRun 3500 100 (1357516340735,1357516341222)=(1357520868584,1357520869085) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 3500 100 (1357516340735,1357516341222) (qLeadingProductBracket_03500)
  simpa only [hc] using h

end TwinJacobsthal
