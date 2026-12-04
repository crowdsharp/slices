import TwinJacobsthal.QCoefficientCertificate30

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_12100 :
    QLeadingProductBracket 1000000000000 12100 (1357611838877,1357611840322) := by
  have hc : qLeadingRoundedRun 12000 100 (1357611586321,1357611587757)=(1357611838877,1357611840322) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 12000 100 (1357611586321,1357611587757) (qLeadingProductBracket_12000)
  simpa only [hc] using h

theorem qLeadingProductBracket_12200 :
    QLeadingProductBracket 1000000000000 12200 (1357612142974,1357612144430) := by
  have hc : qLeadingRoundedRun 12100 100 (1357611838877,1357611840322)=(1357612142974,1357612144430) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 12100 100 (1357611838877,1357611840322) (qLeadingProductBracket_12100)
  simpa only [hc] using h

theorem qLeadingProductBracket_12300 :
    QLeadingProductBracket 1000000000000 12300 (1357612468664,1357612470132) := by
  have hc : qLeadingRoundedRun 12200 100 (1357612142974,1357612144430)=(1357612468664,1357612470132) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 12200 100 (1357612142974,1357612144430) (qLeadingProductBracket_12200)
  simpa only [hc] using h

theorem qLeadingProductBracket_12400 :
    QLeadingProductBracket 1000000000000 12400 (1357612708948,1357612710425) := by
  have hc : qLeadingRoundedRun 12300 100 (1357612468664,1357612470132)=(1357612708948,1357612710425) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 12300 100 (1357612468664,1357612470132) (qLeadingProductBracket_12300)
  simpa only [hc] using h

end TwinJacobsthal
