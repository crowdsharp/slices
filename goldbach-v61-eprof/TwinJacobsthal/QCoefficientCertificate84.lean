import TwinJacobsthal.QCoefficientCertificate83

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_33300 :
    QLeadingProductBracket 1000000000000 33300 (1357633685554,1357633689116) := by
  have hc : qLeadingRoundedRun 33200 100 (1357633663444,1357633667000)=(1357633685554,1357633689116) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 33200 100 (1357633663444,1357633667000) (qLeadingProductBracket_33200)
  simpa only [hc] using h

theorem qLeadingProductBracket_33400 :
    QLeadingProductBracket 1000000000000 33400 (1357633729514,1357633733088) := by
  have hc : qLeadingRoundedRun 33300 100 (1357633685554,1357633689116)=(1357633729514,1357633733088) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 33300 100 (1357633685554,1357633689116) (qLeadingProductBracket_33300)
  simpa only [hc] using h

theorem qLeadingProductBracket_33500 :
    QLeadingProductBracket 1000000000000 33500 (1357633765912,1357633769496) := by
  have hc : qLeadingRoundedRun 33400 100 (1357633729514,1357633733088)=(1357633765912,1357633769496) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 33400 100 (1357633729514,1357633733088) (qLeadingProductBracket_33400)
  simpa only [hc] using h

theorem qLeadingProductBracket_33600 :
    QLeadingProductBracket 1000000000000 33600 (1357633809307,1357633812903) := by
  have hc : qLeadingRoundedRun 33500 100 (1357633765912,1357633769496)=(1357633809307,1357633812903) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 33500 100 (1357633765912,1357633769496) (qLeadingProductBracket_33500)
  simpa only [hc] using h

end TwinJacobsthal
