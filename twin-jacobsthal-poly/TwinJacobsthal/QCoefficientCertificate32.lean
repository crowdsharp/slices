import TwinJacobsthal.QCoefficientCertificate31

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_12500 :
    QLeadingProductBracket 1000000000000 12500 (1357613050560,1357613052050) := by
  have hc : qLeadingRoundedRun 12400 100 (1357612708948,1357612710425)=(1357613050560,1357613052050) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 12400 100 (1357612708948,1357612710425) (qLeadingProductBracket_12400)
  simpa only [hc] using h

theorem qLeadingProductBracket_12600 :
    QLeadingProductBracket 1000000000000 12600 (1357613361063,1357613362565) := by
  have hc : qLeadingRoundedRun 12500 100 (1357613050560,1357613052050)=(1357613361063,1357613362565) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 12500 100 (1357613050560,1357613052050) (qLeadingProductBracket_12500)
  simpa only [hc] using h

theorem qLeadingProductBracket_12700 :
    QLeadingProductBracket 1000000000000 12700 (1357613666747,1357613668261) := by
  have hc : qLeadingRoundedRun 12600 100 (1357613361063,1357613362565)=(1357613666747,1357613668261) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 12600 100 (1357613361063,1357613362565) (qLeadingProductBracket_12600)
  simpa only [hc] using h

theorem qLeadingProductBracket_12800 :
    QLeadingProductBracket 1000000000000 12800 (1357613917259,1357613918783) := by
  have hc : qLeadingRoundedRun 12700 100 (1357613666747,1357613668261)=(1357613917259,1357613918783) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 12700 100 (1357613666747,1357613668261) (qLeadingProductBracket_12700)
  simpa only [hc] using h

end TwinJacobsthal
