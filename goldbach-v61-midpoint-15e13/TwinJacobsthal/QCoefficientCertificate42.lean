import TwinJacobsthal.QCoefficientCertificate41

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_16500 :
    QLeadingProductBracket 1000000000000 16500 (1357621357987,1357621359897) := by
  have hc : qLeadingRoundedRun 16400 100 (1357621177367,1357621179265)=(1357621357987,1357621359897) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 16400 100 (1357621177367,1357621179265) (qLeadingProductBracket_16400)
  simpa only [hc] using h

theorem qLeadingProductBracket_16600 :
    QLeadingProductBracket 1000000000000 16600 (1357621462078,1357621463995) := by
  have hc : qLeadingRoundedRun 16500 100 (1357621357987,1357621359897)=(1357621462078,1357621463995) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 16500 100 (1357621357987,1357621359897) (qLeadingProductBracket_16500)
  simpa only [hc] using h

theorem qLeadingProductBracket_16700 :
    QLeadingProductBracket 1000000000000 16700 (1357621653043,1357621654973) := by
  have hc : qLeadingRoundedRun 16600 100 (1357621462078,1357621463995)=(1357621653043,1357621654973) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 16600 100 (1357621462078,1357621463995) (qLeadingProductBracket_16600)
  simpa only [hc] using h

theorem qLeadingProductBracket_16800 :
    QLeadingProductBracket 1000000000000 16800 (1357621754697,1357621756634) := by
  have hc : qLeadingRoundedRun 16700 100 (1357621653043,1357621654973)=(1357621754697,1357621756634) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 16700 100 (1357621653043,1357621654973) (qLeadingProductBracket_16700)
  simpa only [hc] using h

end TwinJacobsthal
