import TwinJacobsthal.QCoefficientCertificate48

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_19300 :
    QLeadingProductBracket 1000000000000 19300 (1357624883737,1357624885922) := by
  have hc : qLeadingRoundedRun 19200 100 (1357624762726,1357624764900)=(1357624883737,1357624885922) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 19200 100 (1357624762726,1357624764900) (qLeadingProductBracket_19200)
  simpa only [hc] using h

theorem qLeadingProductBracket_19400 :
    QLeadingProductBracket 1000000000000 19400 (1357624981612,1357624983806) := by
  have hc : qLeadingRoundedRun 19300 100 (1357624883737,1357624885922)=(1357624981612,1357624983806) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 19300 100 (1357624883737,1357624885922) (qLeadingProductBracket_19300)
  simpa only [hc] using h

theorem qLeadingProductBracket_19500 :
    QLeadingProductBracket 1000000000000 19500 (1357625153925,1357625156135) := by
  have hc : qLeadingRoundedRun 19400 100 (1357624981612,1357624983806)=(1357625153925,1357625156135) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 19400 100 (1357624981612,1357624983806) (qLeadingProductBracket_19400)
  simpa only [hc] using h

theorem qLeadingProductBracket_19600 :
    QLeadingProductBracket 1000000000000 19600 (1357625271129,1357625273350) := by
  have hc : qLeadingRoundedRun 19500 100 (1357625153925,1357625156135)=(1357625271129,1357625273350) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 19500 100 (1357625153925,1357625156135) (qLeadingProductBracket_19500)
  simpa only [hc] using h

end TwinJacobsthal
