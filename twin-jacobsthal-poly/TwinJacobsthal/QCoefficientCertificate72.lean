import TwinJacobsthal.QCoefficientCertificate71

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_28500 :
    QLeadingProductBracket 1000000000000 28500 (1357631692295,1357631695393) := by
  have hc : qLeadingRoundedRun 28400 100 (1357631636932,1357631640019)=(1357631692295,1357631695393) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 28400 100 (1357631636932,1357631640019) (qLeadingProductBracket_28400)
  simpa only [hc] using h

theorem qLeadingProductBracket_28600 :
    QLeadingProductBracket 1000000000000 28600 (1357631752225,1357631755335) := by
  have hc : qLeadingRoundedRun 28500 100 (1357631692295,1357631695393)=(1357631752225,1357631755335) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 28500 100 (1357631692295,1357631695393) (qLeadingProductBracket_28500)
  simpa only [hc] using h

theorem qLeadingProductBracket_28700 :
    QLeadingProductBracket 1000000000000 28700 (1357631821711,1357631824835) := by
  have hc : qLeadingRoundedRun 28600 100 (1357631752225,1357631755335)=(1357631821711,1357631824835) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 28600 100 (1357631752225,1357631755335) (qLeadingProductBracket_28600)
  simpa only [hc] using h

theorem qLeadingProductBracket_28800 :
    QLeadingProductBracket 1000000000000 28800 (1357631870988,1357631874122) := by
  have hc : qLeadingRoundedRun 28700 100 (1357631821711,1357631824835)=(1357631870988,1357631874122) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 28700 100 (1357631821711,1357631824835) (qLeadingProductBracket_28700)
  simpa only [hc] using h

end TwinJacobsthal
