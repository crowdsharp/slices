import TwinJacobsthal.QCoefficientCertificate11

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_04500 :
    QLeadingProductBracket 1000000000000 4500 (1357547913738,1357547914346) := by
  have hc : qLeadingRoundedRun 4400 100 (1357545652635,1357545653232)=(1357547913738,1357547914346) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 4400 100 (1357545652635,1357545653232) (qLeadingProductBracket_04400)
  simpa only [hc] using h

theorem qLeadingProductBracket_04600 :
    QLeadingProductBracket 1000000000000 4600 (1357550277321,1357550277941) := by
  have hc : qLeadingRoundedRun 4500 100 (1357547913738,1357547914346)=(1357550277321,1357550277941) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 4500 100 (1357547913738,1357547914346) (qLeadingProductBracket_04500)
  simpa only [hc] using h

theorem qLeadingProductBracket_04700 :
    QLeadingProductBracket 1000000000000 4700 (1357552537558,1357552538190) := by
  have hc : qLeadingRoundedRun 4600 100 (1357550277321,1357550277941)=(1357552537558,1357552538190) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 4600 100 (1357550277321,1357550277941) (qLeadingProductBracket_04600)
  simpa only [hc] using h

theorem qLeadingProductBracket_04800 :
    QLeadingProductBracket 1000000000000 4800 (1357554698911,1357554699555) := by
  have hc : qLeadingRoundedRun 4700 100 (1357552537558,1357552538190)=(1357554698911,1357554699555) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 4700 100 (1357552537558,1357552538190) (qLeadingProductBracket_04700)
  simpa only [hc] using h

end TwinJacobsthal
