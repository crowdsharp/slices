import TwinJacobsthal.QCoefficientCertificate86

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_34500 :
    QLeadingProductBracket 1000000000000 34500 (1357634115018,1357634118701) := by
  have hc : qLeadingRoundedRun 34400 100 (1357634080714,1357634084387)=(1357634115018,1357634118701) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 34400 100 (1357634080714,1357634084387) (qLeadingProductBracket_34400)
  simpa only [hc] using h

theorem qLeadingProductBracket_34600 :
    QLeadingProductBracket 1000000000000 34600 (1357634149146,1357634152839) := by
  have hc : qLeadingRoundedRun 34500 100 (1357634115018,1357634118701)=(1357634149146,1357634152839) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 34500 100 (1357634115018,1357634118701) (qLeadingProductBracket_34500)
  simpa only [hc] using h

theorem qLeadingProductBracket_34700 :
    QLeadingProductBracket 1000000000000 34700 (1357634186456,1357634190160) := by
  have hc : qLeadingRoundedRun 34600 100 (1357634149146,1357634152839)=(1357634186456,1357634190160) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 34600 100 (1357634149146,1357634152839) (qLeadingProductBracket_34600)
  simpa only [hc] using h

theorem qLeadingProductBracket_34800 :
    QLeadingProductBracket 1000000000000 34800 (1357634216818,1357634220531) := by
  have hc : qLeadingRoundedRun 34700 100 (1357634186456,1357634190160)=(1357634216818,1357634220531) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 34700 100 (1357634186456,1357634190160) (qLeadingProductBracket_34700)
  simpa only [hc] using h

end TwinJacobsthal
