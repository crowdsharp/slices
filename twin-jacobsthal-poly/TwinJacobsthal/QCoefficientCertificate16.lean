import TwinJacobsthal.QCoefficientCertificate15

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_06100 :
    QLeadingProductBracket 1000000000000 6100 (1357575406513,1357575407306) := by
  have hc : qLeadingRoundedRun 6000 100 (1357574072018,1357574072799)=(1357575406513,1357575407306) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 6000 100 (1357574072018,1357574072799) (qLeadingProductBracket_06000)
  simpa only [hc] using h

theorem qLeadingProductBracket_06200 :
    QLeadingProductBracket 1000000000000 6200 (1357576592082,1357576592886) := by
  have hc : qLeadingRoundedRun 6100 100 (1357575406513,1357575407306)=(1357576592082,1357576592886) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 6100 100 (1357575406513,1357575407306) (qLeadingProductBracket_06100)
  simpa only [hc] using h

theorem qLeadingProductBracket_06300 :
    QLeadingProductBracket 1000000000000 6300 (1357577947684,1357577948501) := by
  have hc : qLeadingRoundedRun 6200 100 (1357576592082,1357576592886)=(1357577947684,1357577948501) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 6200 100 (1357576592082,1357576592886) (qLeadingProductBracket_06200)
  simpa only [hc] using h

theorem qLeadingProductBracket_06400 :
    QLeadingProductBracket 1000000000000 6400 (1357579463336,1357579464168) := by
  have hc : qLeadingRoundedRun 6300 100 (1357577947684,1357577948501)=(1357579463336,1357579464168) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 6300 100 (1357577947684,1357577948501) (qLeadingProductBracket_06300)
  simpa only [hc] using h

end TwinJacobsthal
