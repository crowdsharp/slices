import TwinJacobsthal.QCoefficientCertificate82

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_32900 :
    QLeadingProductBracket 1000000000000 32900 (1357633540370,1357633543893) := by
  have hc : qLeadingRoundedRun 32800 100 (1357633510159,1357633513674)=(1357633540370,1357633543893) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 32800 100 (1357633510159,1357633513674) (qLeadingProductBracket_32800)
  simpa only [hc] using h

theorem qLeadingProductBracket_33000 :
    QLeadingProductBracket 1000000000000 33000 (1357633589118,1357633592654) := by
  have hc : qLeadingRoundedRun 32900 100 (1357633540370,1357633543893)=(1357633589118,1357633592654) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 32900 100 (1357633540370,1357633543893) (qLeadingProductBracket_32900)
  simpa only [hc] using h

theorem qLeadingProductBracket_33100 :
    QLeadingProductBracket 1000000000000 33100 (1357633626397,1357633629943) := by
  have hc : qLeadingRoundedRun 33000 100 (1357633589118,1357633592654)=(1357633626397,1357633629943) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 33000 100 (1357633589118,1357633592654) (qLeadingProductBracket_33000)
  simpa only [hc] using h

theorem qLeadingProductBracket_33200 :
    QLeadingProductBracket 1000000000000 33200 (1357633663444,1357633667000) := by
  have hc : qLeadingRoundedRun 33100 100 (1357633626397,1357633629943)=(1357633663444,1357633667000) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 33100 100 (1357633626397,1357633629943) (qLeadingProductBracket_33100)
  simpa only [hc] using h

end TwinJacobsthal
