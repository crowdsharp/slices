import TwinJacobsthal.QCoefficientCertificate53

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_21300 :
    QLeadingProductBracket 1000000000000 21300 (1357626909752,1357626912141) := by
  have hc : qLeadingRoundedRun 21200 100 (1357626846604,1357626848986)=(1357626909752,1357626912141) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 21200 100 (1357626846604,1357626848986) (qLeadingProductBracket_21200)
  simpa only [hc] using h

theorem qLeadingProductBracket_21400 :
    QLeadingProductBracket 1000000000000 21400 (1357627008008,1357627010408) := by
  have hc : qLeadingRoundedRun 21300 100 (1357626909752,1357626912141)=(1357627008008,1357627010408) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 21300 100 (1357626909752,1357626912141) (qLeadingProductBracket_21300)
  simpa only [hc] using h

theorem qLeadingProductBracket_21500 :
    QLeadingProductBracket 1000000000000 21500 (1357627096463,1357627098873) := by
  have hc : qLeadingRoundedRun 21400 100 (1357627008008,1357627010408)=(1357627096463,1357627098873) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 21400 100 (1357627008008,1357627010408) (qLeadingProductBracket_21400)
  simpa only [hc] using h

theorem qLeadingProductBracket_21600 :
    QLeadingProductBracket 1000000000000 21600 (1357627210437,1357627212860) := by
  have hc : qLeadingRoundedRun 21500 100 (1357627096463,1357627098873)=(1357627210437,1357627212860) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 21500 100 (1357627096463,1357627098873) (qLeadingProductBracket_21500)
  simpa only [hc] using h

end TwinJacobsthal
