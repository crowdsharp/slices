import TwinJacobsthal.QCoefficientCertificate43

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_17300 :
    QLeadingProductBracket 1000000000000 17300 (1357622455924,1357622457911) := by
  have hc : qLeadingRoundedRun 17200 100 (1357622332702,1357622334680)=(1357622455924,1357622457911) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 17200 100 (1357622332702,1357622334680) (qLeadingProductBracket_17200)
  simpa only [hc] using h

theorem qLeadingProductBracket_17400 :
    QLeadingProductBracket 1000000000000 17400 (1357622618166,1357622620165) := by
  have hc : qLeadingRoundedRun 17300 100 (1357622455924,1357622457911)=(1357622618166,1357622620165) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 17300 100 (1357622455924,1357622457911) (qLeadingProductBracket_17300)
  simpa only [hc] using h

theorem qLeadingProductBracket_17500 :
    QLeadingProductBracket 1000000000000 17500 (1357622791918,1357622793930) := by
  have hc : qLeadingRoundedRun 17400 100 (1357622618166,1357622620165)=(1357622791918,1357622793930) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 17400 100 (1357622618166,1357622620165) (qLeadingProductBracket_17400)
  simpa only [hc] using h

theorem qLeadingProductBracket_17600 :
    QLeadingProductBracket 1000000000000 17600 (1357622923979,1357622926001) := by
  have hc : qLeadingRoundedRun 17500 100 (1357622791918,1357622793930)=(1357622923979,1357622926001) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 17500 100 (1357622791918,1357622793930) (qLeadingProductBracket_17500)
  simpa only [hc] using h

end TwinJacobsthal
