import TwinJacobsthal.QCoefficientCertificate24

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_09700 :
    QLeadingProductBracket 1000000000000 9700 (1357603137937,1357603139132) := by
  have hc : qLeadingRoundedRun 9600 100 (1357602568965,1357602570147)=(1357603137937,1357603139132) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 9600 100 (1357602568965,1357602570147) (qLeadingProductBracket_09600)
  simpa only [hc] using h

theorem qLeadingProductBracket_09800 :
    QLeadingProductBracket 1000000000000 9800 (1357603608823,1357603610029) := by
  have hc : qLeadingRoundedRun 9700 100 (1357603137937,1357603139132)=(1357603608823,1357603610029) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 9700 100 (1357603137937,1357603139132) (qLeadingProductBracket_09700)
  simpa only [hc] using h

theorem qLeadingProductBracket_09900 :
    QLeadingProductBracket 1000000000000 9900 (1357604113111,1357604114329) := by
  have hc : qLeadingRoundedRun 9800 100 (1357603608823,1357603610029)=(1357604113111,1357604114329) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 9800 100 (1357603608823,1357603610029) (qLeadingProductBracket_09800)
  simpa only [hc] using h

theorem qLeadingProductBracket_10000 :
    QLeadingProductBracket 1000000000000 10000 (1357604484453,1357604485680) := by
  have hc : qLeadingRoundedRun 9900 100 (1357604113111,1357604114329)=(1357604484453,1357604485680) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 9900 100 (1357604113111,1357604114329) (qLeadingProductBracket_09900)
  simpa only [hc] using h

end TwinJacobsthal
