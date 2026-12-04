import TwinJacobsthal.QCoefficientCertificate35

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_14100 :
    QLeadingProductBracket 1000000000000 14100 (1357616987452,1357616989112) := by
  have hc : qLeadingRoundedRun 14000 100 (1357616781157,1357616782807)=(1357616987452,1357616989112) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 14000 100 (1357616781157,1357616782807) (qLeadingProductBracket_14000)
  simpa only [hc] using h

theorem qLeadingProductBracket_14200 :
    QLeadingProductBracket 1000000000000 14200 (1357617150023,1357617151691) := by
  have hc : qLeadingRoundedRun 14100 100 (1357616987452,1357616989112)=(1357617150023,1357617151691) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 14100 100 (1357616987452,1357616989112) (qLeadingProductBracket_14100)
  simpa only [hc] using h

theorem qLeadingProductBracket_14300 :
    QLeadingProductBracket 1000000000000 14300 (1357617290441,1357617292116) := by
  have hc : qLeadingRoundedRun 14200 100 (1357617150023,1357617151691)=(1357617290441,1357617292116) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 14200 100 (1357617150023,1357617151691) (qLeadingProductBracket_14200)
  simpa only [hc] using h

theorem qLeadingProductBracket_14400 :
    QLeadingProductBracket 1000000000000 14400 (1357617468573,1357617470257) := by
  have hc : qLeadingRoundedRun 14300 100 (1357617290441,1357617292116)=(1357617468573,1357617470257) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 14300 100 (1357617290441,1357617292116) (qLeadingProductBracket_14300)
  simpa only [hc] using h

end TwinJacobsthal
