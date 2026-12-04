import TwinJacobsthal.QCoefficientCertificate99

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_39700 :
    QLeadingProductBracket 1000000000000 39700 (1357635563712,1357635567882) := by
  have hc : qLeadingRoundedRun 39600 100 (1357635542984,1357635547146)=(1357635563712,1357635567882) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 39600 100 (1357635542984,1357635547146) (qLeadingProductBracket_39600)
  simpa only [hc] using h

theorem qLeadingProductBracket_39800 :
    QLeadingProductBracket 1000000000000 39800 (1357635592062,1357635596243) := by
  have hc : qLeadingRoundedRun 39700 100 (1357635563712,1357635567882)=(1357635592062,1357635596243) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 39700 100 (1357635563712,1357635567882) (qLeadingProductBracket_39700)
  simpa only [hc] using h

theorem qLeadingProductBracket_39900 :
    QLeadingProductBracket 1000000000000 39900 (1357635622829,1357635627022) := by
  have hc : qLeadingRoundedRun 39800 100 (1357635592062,1357635596243)=(1357635622829,1357635627022) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 39800 100 (1357635592062,1357635596243) (qLeadingProductBracket_39800)
  simpa only [hc] using h

theorem qLeadingProductBracket_40000 :
    QLeadingProductBracket 1000000000000 40000 (1357635643236,1357635647437) := by
  have hc : qLeadingRoundedRun 39900 100 (1357635622829,1357635627022)=(1357635643236,1357635647437) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 39900 100 (1357635622829,1357635627022) (qLeadingProductBracket_39900)
  simpa only [hc] using h

end TwinJacobsthal
