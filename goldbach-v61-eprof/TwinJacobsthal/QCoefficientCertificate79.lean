import TwinJacobsthal.QCoefficientCertificate78

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_31300 :
    QLeadingProductBracket 1000000000000 31300 (1357632940012,1357632943383) := by
  have hc : qLeadingRoundedRun 31200 100 (1357632894134,1357632897494)=(1357632940012,1357632943383) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 31200 100 (1357632894134,1357632897494) (qLeadingProductBracket_31200)
  simpa only [hc] using h

theorem qLeadingProductBracket_31400 :
    QLeadingProductBracket 1000000000000 31400 (1357632989723,1357632993106) := by
  have hc : qLeadingRoundedRun 31300 100 (1357632940012,1357632943383)=(1357632989723,1357632993106) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 31300 100 (1357632940012,1357632943383) (qLeadingProductBracket_31300)
  simpa only [hc] using h

theorem qLeadingProductBracket_31500 :
    QLeadingProductBracket 1000000000000 31500 (1357633006161,1357633009548) := by
  have hc : qLeadingRoundedRun 31400 100 (1357632989723,1357632993106)=(1357633006161,1357633009548) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 31400 100 (1357632989723,1357632993106) (qLeadingProductBracket_31400)
  simpa only [hc] using h

theorem qLeadingProductBracket_31600 :
    QLeadingProductBracket 1000000000000 31600 (1357633047093,1357633050490) := by
  have hc : qLeadingRoundedRun 31500 100 (1357633006161,1357633009548)=(1357633047093,1357633050490) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 31500 100 (1357633006161,1357633009548) (qLeadingProductBracket_31500)
  simpa only [hc] using h

end TwinJacobsthal
