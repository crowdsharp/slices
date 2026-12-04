import TwinJacobsthal.QCoefficientCertificate60

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_24100 :
    QLeadingProductBracket 1000000000000 24100 (1357629210615,1357629213294) := by
  have hc : qLeadingRoundedRun 24000 100 (1357629119078,1357629121744)=(1357629210615,1357629213294) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 24000 100 (1357629119078,1357629121744) (qLeadingProductBracket_24000)
  simpa only [hc] using h

theorem qLeadingProductBracket_24200 :
    QLeadingProductBracket 1000000000000 24200 (1357629294471,1357629297162) := by
  have hc : qLeadingRoundedRun 24100 100 (1357629210615,1357629213294)=(1357629294471,1357629297162) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 24100 100 (1357629210615,1357629213294) (qLeadingProductBracket_24100)
  simpa only [hc] using h

theorem qLeadingProductBracket_24300 :
    QLeadingProductBracket 1000000000000 24300 (1357629342995,1357629345693) := by
  have hc : qLeadingRoundedRun 24200 100 (1357629294471,1357629297162)=(1357629342995,1357629345693) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 24200 100 (1357629294471,1357629297162) (qLeadingProductBracket_24200)
  simpa only [hc] using h

theorem qLeadingProductBracket_24400 :
    QLeadingProductBracket 1000000000000 24400 (1357629397916,1357629400622) := by
  have hc : qLeadingRoundedRun 24300 100 (1357629342995,1357629345693)=(1357629397916,1357629400622) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 24300 100 (1357629342995,1357629345693) (qLeadingProductBracket_24300)
  simpa only [hc] using h

end TwinJacobsthal
