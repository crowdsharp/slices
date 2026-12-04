import TwinJacobsthal.QCoefficientCertificate52

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_20900 :
    QLeadingProductBracket 1000000000000 20900 (1357626543498,1357626545847) := by
  have hc : qLeadingRoundedRun 20800 100 (1357626459274,1357626461614)=(1357626543498,1357626545847) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 20800 100 (1357626459274,1357626461614) (qLeadingProductBracket_20800)
  simpa only [hc] using h

theorem qLeadingProductBracket_21000 :
    QLeadingProductBracket 1000000000000 21000 (1357626627035,1357626629393) := by
  have hc : qLeadingRoundedRun 20900 100 (1357626543498,1357626545847)=(1357626627035,1357626629393) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 20900 100 (1357626543498,1357626545847) (qLeadingProductBracket_20900)
  simpa only [hc] using h

theorem qLeadingProductBracket_21100 :
    QLeadingProductBracket 1000000000000 21100 (1357626728282,1357626730651) := by
  have hc : qLeadingRoundedRun 21000 100 (1357626627035,1357626629393)=(1357626728282,1357626730651) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 21000 100 (1357626627035,1357626629393) (qLeadingProductBracket_21000)
  simpa only [hc] using h

theorem qLeadingProductBracket_21200 :
    QLeadingProductBracket 1000000000000 21200 (1357626846604,1357626848986) := by
  have hc : qLeadingRoundedRun 21100 100 (1357626728282,1357626730651)=(1357626846604,1357626848986) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 21100 100 (1357626728282,1357626730651) (qLeadingProductBracket_21100)
  simpa only [hc] using h

end TwinJacobsthal
