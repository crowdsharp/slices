import TwinJacobsthal.QCoefficientCertificate51

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_20500 :
    QLeadingProductBracket 1000000000000 20500 (1357626182399,1357626184710) := by
  have hc : qLeadingRoundedRun 20400 100 (1357626104463,1357626106766)=(1357626182399,1357626184710) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 20400 100 (1357626104463,1357626106766) (qLeadingProductBracket_20400)
  simpa only [hc] using h

theorem qLeadingProductBracket_20600 :
    QLeadingProductBracket 1000000000000 20600 (1357626278872,1357626281193) := by
  have hc : qLeadingRoundedRun 20500 100 (1357626182399,1357626184710)=(1357626278872,1357626281193) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 20500 100 (1357626182399,1357626184710) (qLeadingProductBracket_20500)
  simpa only [hc] using h

theorem qLeadingProductBracket_20700 :
    QLeadingProductBracket 1000000000000 20700 (1357626345723,1357626348051) := by
  have hc : qLeadingRoundedRun 20600 100 (1357626278872,1357626281193)=(1357626345723,1357626348051) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 20600 100 (1357626278872,1357626281193) (qLeadingProductBracket_20600)
  simpa only [hc] using h

theorem qLeadingProductBracket_20800 :
    QLeadingProductBracket 1000000000000 20800 (1357626459274,1357626461614) := by
  have hc : qLeadingRoundedRun 20700 100 (1357626345723,1357626348051)=(1357626459274,1357626461614) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 20700 100 (1357626345723,1357626348051) (qLeadingProductBracket_20700)
  simpa only [hc] using h

end TwinJacobsthal
