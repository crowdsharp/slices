import TwinJacobsthal.QCoefficientCertificate50

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_20100 :
    QLeadingProductBracket 1000000000000 20100 (1357625766610,1357625768879) := by
  have hc : qLeadingRoundedRun 20000 100 (1357625675382,1357625677642)=(1357625766610,1357625768879) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 20000 100 (1357625675382,1357625677642) (qLeadingProductBracket_20000)
  simpa only [hc] using h

theorem qLeadingProductBracket_20200 :
    QLeadingProductBracket 1000000000000 20200 (1357625897140,1357625899422) := by
  have hc : qLeadingRoundedRun 20100 100 (1357625766610,1357625768879)=(1357625897140,1357625899422) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 20100 100 (1357625766610,1357625768879) (qLeadingProductBracket_20100)
  simpa only [hc] using h

theorem qLeadingProductBracket_20300 :
    QLeadingProductBracket 1000000000000 20300 (1357625986533,1357625988824) := by
  have hc : qLeadingRoundedRun 20200 100 (1357625897140,1357625899422)=(1357625986533,1357625988824) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 20200 100 (1357625897140,1357625899422) (qLeadingProductBracket_20200)
  simpa only [hc] using h

theorem qLeadingProductBracket_20400 :
    QLeadingProductBracket 1000000000000 20400 (1357626104463,1357626106766) := by
  have hc : qLeadingRoundedRun 20300 100 (1357625986533,1357625988824)=(1357626104463,1357626106766) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 20300 100 (1357625986533,1357625988824) (qLeadingProductBracket_20300)
  simpa only [hc] using h

end TwinJacobsthal
