import TwinJacobsthal.QCoefficientCertificate13

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_05300 :
    QLeadingProductBracket 1000000000000 5300 (1357563665318,1357563666018) := by
  have hc : qLeadingRoundedRun 5200 100 (1357562188968,1357562189658)=(1357563665318,1357563666018) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 5200 100 (1357562188968,1357562189658) (qLeadingProductBracket_05200)
  simpa only [hc] using h

theorem qLeadingProductBracket_05400 :
    QLeadingProductBracket 1000000000000 5400 (1357565087179,1357565087889) := by
  have hc : qLeadingRoundedRun 5300 100 (1357563665318,1357563666018)=(1357565087179,1357565087889) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 5300 100 (1357563665318,1357563666018) (qLeadingProductBracket_05300)
  simpa only [hc] using h

theorem qLeadingProductBracket_05500 :
    QLeadingProductBracket 1000000000000 5500 (1357566874207,1357566874930) := by
  have hc : qLeadingRoundedRun 5400 100 (1357565087179,1357565087889)=(1357566874207,1357566874930) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 5400 100 (1357565087179,1357565087889) (qLeadingProductBracket_05400)
  simpa only [hc] using h

theorem qLeadingProductBracket_05600 :
    QLeadingProductBracket 1000000000000 5600 (1357568598530,1357568599266) := by
  have hc : qLeadingRoundedRun 5500 100 (1357566874207,1357566874930)=(1357568598530,1357568599266) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 5500 100 (1357566874207,1357566874930) (qLeadingProductBracket_05500)
  simpa only [hc] using h

end TwinJacobsthal
