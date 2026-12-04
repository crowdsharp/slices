import TwinJacobsthal.QCoefficientCertificate93

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_37300 :
    QLeadingProductBracket 1000000000000 37300 (1357634947217,1357634951163) := by
  have hc : qLeadingRoundedRun 37200 100 (1357634926663,1357634930602)=(1357634947217,1357634951163) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 37200 100 (1357634926663,1357634930602) (qLeadingProductBracket_37200)
  simpa only [hc] using h

theorem qLeadingProductBracket_37400 :
    QLeadingProductBracket 1000000000000 37400 (1357634982255,1357634986213) := by
  have hc : qLeadingRoundedRun 37300 100 (1357634947217,1357634951163)=(1357634982255,1357634986213) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 37300 100 (1357634947217,1357634951163) (qLeadingProductBracket_37300)
  simpa only [hc] using h

theorem qLeadingProductBracket_37500 :
    QLeadingProductBracket 1000000000000 37500 (1357635005477,1357635009443) := by
  have hc : qLeadingRoundedRun 37400 100 (1357634982255,1357634986213)=(1357635005477,1357635009443) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 37400 100 (1357634982255,1357634986213) (qLeadingProductBracket_37400)
  simpa only [hc] using h

theorem qLeadingProductBracket_37600 :
    QLeadingProductBracket 1000000000000 37600 (1357635048803,1357635052784) := by
  have hc : qLeadingRoundedRun 37500 100 (1357635005477,1357635009443)=(1357635048803,1357635052784) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 37500 100 (1357635005477,1357635009443) (qLeadingProductBracket_37500)
  simpa only [hc] using h

end TwinJacobsthal
