import TwinJacobsthal.QCoefficientCertificate32

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_12900 :
    QLeadingProductBracket 1000000000000 12900 (1357614139233,1357614140766) := by
  have hc : qLeadingRoundedRun 12800 100 (1357613917259,1357613918783)=(1357614139233,1357614140766) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 12800 100 (1357613917259,1357613918783) (qLeadingProductBracket_12800)
  simpa only [hc] using h

theorem qLeadingProductBracket_13000 :
    QLeadingProductBracket 1000000000000 13000 (1357614430935,1357614432480) := by
  have hc : qLeadingRoundedRun 12900 100 (1357614139233,1357614140766)=(1357614430935,1357614432480) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 12900 100 (1357614139233,1357614140766) (qLeadingProductBracket_12900)
  simpa only [hc] using h

theorem qLeadingProductBracket_13100 :
    QLeadingProductBracket 1000000000000 13100 (1357614694431,1357614695987) := by
  have hc : qLeadingRoundedRun 13000 100 (1357614430935,1357614432480)=(1357614694431,1357614695987) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 13000 100 (1357614430935,1357614432480) (qLeadingProductBracket_13000)
  simpa only [hc] using h

theorem qLeadingProductBracket_13200 :
    QLeadingProductBracket 1000000000000 13200 (1357614977085,1357614978653) := by
  have hc : qLeadingRoundedRun 13100 100 (1357614694431,1357614695987)=(1357614977085,1357614978653) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 13100 100 (1357614694431,1357614695987) (qLeadingProductBracket_13100)
  simpa only [hc] using h

end TwinJacobsthal
