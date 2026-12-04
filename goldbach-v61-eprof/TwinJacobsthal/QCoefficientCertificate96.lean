import TwinJacobsthal.QCoefficientCertificate95

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_38100 :
    QLeadingProductBracket 1000000000000 38100 (1357635162515,1357635166536) := by
  have hc : qLeadingRoundedRun 38000 100 (1357635145640,1357635149655)=(1357635162515,1357635166536) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 38000 100 (1357635145640,1357635149655) (qLeadingProductBracket_38000)
  simpa only [hc] using h

theorem qLeadingProductBracket_38200 :
    QLeadingProductBracket 1000000000000 38200 (1357635187682,1357635191712) := by
  have hc : qLeadingRoundedRun 38100 100 (1357635162515,1357635166536)=(1357635187682,1357635191712) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 38100 100 (1357635162515,1357635166536) (qLeadingProductBracket_38100)
  simpa only [hc] using h

theorem qLeadingProductBracket_38300 :
    QLeadingProductBracket 1000000000000 38300 (1357635215512,1357635219552) := by
  have hc : qLeadingRoundedRun 38200 100 (1357635187682,1357635191712)=(1357635215512,1357635219552) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 38200 100 (1357635187682,1357635191712) (qLeadingProductBracket_38200)
  simpa only [hc] using h

theorem qLeadingProductBracket_38400 :
    QLeadingProductBracket 1000000000000 38400 (1357635243213,1357635247263) := by
  have hc : qLeadingRoundedRun 38300 100 (1357635215512,1357635219552)=(1357635243213,1357635247263) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 38300 100 (1357635215512,1357635219552) (qLeadingProductBracket_38300)
  simpa only [hc] using h

end TwinJacobsthal
