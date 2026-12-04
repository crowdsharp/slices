import TwinJacobsthal.QCoefficientCertificate38

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_15300 :
    QLeadingProductBracket 1000000000000 15300 (1357619337474,1357619339259) := by
  have hc : qLeadingRoundedRun 15200 100 (1357619127617,1357619129390)=(1357619337474,1357619339259) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 15200 100 (1357619127617,1357619129390) (qLeadingProductBracket_15200)
  simpa only [hc] using h

theorem qLeadingProductBracket_15400 :
    QLeadingProductBracket 1000000000000 15400 (1357619544924,1357619546721) := by
  have hc : qLeadingRoundedRun 15300 100 (1357619337474,1357619339259)=(1357619544924,1357619546721) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 15300 100 (1357619337474,1357619339259) (qLeadingProductBracket_15300)
  simpa only [hc] using h

theorem qLeadingProductBracket_15500 :
    QLeadingProductBracket 1000000000000 15500 (1357619732582,1357619734390) := by
  have hc : qLeadingRoundedRun 15400 100 (1357619544924,1357619546721)=(1357619732582,1357619734390) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 15400 100 (1357619544924,1357619546721) (qLeadingProductBracket_15400)
  simpa only [hc] using h

theorem qLeadingProductBracket_15600 :
    QLeadingProductBracket 1000000000000 15600 (1357619867287,1357619869103) := by
  have hc : qLeadingRoundedRun 15500 100 (1357619732582,1357619734390)=(1357619867287,1357619869103) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 15500 100 (1357619732582,1357619734390) (qLeadingProductBracket_15500)
  simpa only [hc] using h

end TwinJacobsthal
