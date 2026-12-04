import TwinJacobsthal.QCoefficientCertificate47

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_18900 :
    QLeadingProductBracket 1000000000000 18900 (1357624470716,1357624472864) := by
  have hc : qLeadingRoundedRun 18800 100 (1357624413427,1357624415570)=(1357624470716,1357624472864) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 18800 100 (1357624413427,1357624415570) (qLeadingProductBracket_18800)
  simpa only [hc] using h

theorem qLeadingProductBracket_19000 :
    QLeadingProductBracket 1000000000000 19000 (1357624561548,1357624563704) := by
  have hc : qLeadingRoundedRun 18900 100 (1357624470716,1357624472864)=(1357624561548,1357624563704) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 18900 100 (1357624470716,1357624472864) (qLeadingProductBracket_18900)
  simpa only [hc] using h

theorem qLeadingProductBracket_19100 :
    QLeadingProductBracket 1000000000000 19100 (1357624685024,1357624687191) := by
  have hc : qLeadingRoundedRun 19000 100 (1357624561548,1357624563704)=(1357624685024,1357624687191) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 19000 100 (1357624561548,1357624563704) (qLeadingProductBracket_19000)
  simpa only [hc] using h

theorem qLeadingProductBracket_19200 :
    QLeadingProductBracket 1000000000000 19200 (1357624762726,1357624764900) := by
  have hc : qLeadingRoundedRun 19100 100 (1357624685024,1357624687191)=(1357624762726,1357624764900) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 19100 100 (1357624685024,1357624687191) (qLeadingProductBracket_19100)
  simpa only [hc] using h

end TwinJacobsthal
