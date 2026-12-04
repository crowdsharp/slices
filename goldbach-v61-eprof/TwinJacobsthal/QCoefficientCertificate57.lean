import TwinJacobsthal.QCoefficientCertificate56

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_22500 :
    QLeadingProductBracket 1000000000000 22500 (1357627965274,1357627967787) := by
  have hc : qLeadingRoundedRun 22400 100 (1357627900639,1357627903144)=(1357627965274,1357627967787) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 22400 100 (1357627900639,1357627903144) (qLeadingProductBracket_22400)
  simpa only [hc] using h

theorem qLeadingProductBracket_22600 :
    QLeadingProductBracket 1000000000000 22600 (1357628037402,1357628039924) := by
  have hc : qLeadingRoundedRun 22500 100 (1357627965274,1357627967787)=(1357628037402,1357628039924) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 22500 100 (1357627965274,1357627967787) (qLeadingProductBracket_22500)
  simpa only [hc] using h

theorem qLeadingProductBracket_22700 :
    QLeadingProductBracket 1000000000000 22700 (1357628132626,1357628135160) := by
  have hc : qLeadingRoundedRun 22600 100 (1357628037402,1357628039924)=(1357628132626,1357628135160) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 22600 100 (1357628037402,1357628039924) (qLeadingProductBracket_22600)
  simpa only [hc] using h

theorem qLeadingProductBracket_22800 :
    QLeadingProductBracket 1000000000000 22800 (1357628219206,1357628221751) := by
  have hc : qLeadingRoundedRun 22700 100 (1357628132626,1357628135160)=(1357628219206,1357628221751) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 22700 100 (1357628132626,1357628135160) (qLeadingProductBracket_22700)
  simpa only [hc] using h

end TwinJacobsthal
