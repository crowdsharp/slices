import TwinJacobsthal.QCoefficientCertificate05

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_02100 :
    QLeadingProductBracket 1000000000000 2100 (1357420467054,1357420467369) := by
  have hc : qLeadingRoundedRun 2000 100 (1357406934362,1357406934663)=(1357420467054,1357420467369) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 2000 100 (1357406934362,1357406934663) (qLeadingProductBracket_02000)
  simpa only [hc] using h

theorem qLeadingProductBracket_02200 :
    QLeadingProductBracket 1000000000000 2200 (1357429365968,1357429366293) := by
  have hc : qLeadingRoundedRun 2100 100 (1357420467054,1357420467369)=(1357429365968,1357429366293) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 2100 100 (1357420467054,1357420467369) (qLeadingProductBracket_02100)
  simpa only [hc] using h

theorem qLeadingProductBracket_02300 :
    QLeadingProductBracket 1000000000000 2300 (1357441420211,1357441420551) := by
  have hc : qLeadingRoundedRun 2200 100 (1357429365968,1357429366293)=(1357441420211,1357441420551) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 2200 100 (1357429365968,1357429366293) (qLeadingProductBracket_02200)
  simpa only [hc] using h

theorem qLeadingProductBracket_02400 :
    QLeadingProductBracket 1000000000000 2400 (1357452407288,1357452407643) := by
  have hc : qLeadingRoundedRun 2300 100 (1357441420211,1357441420551)=(1357452407288,1357452407643) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 2300 100 (1357441420211,1357441420551) (qLeadingProductBracket_02300)
  simpa only [hc] using h

end TwinJacobsthal
