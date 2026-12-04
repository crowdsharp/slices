import TwinJacobsthal.QCoefficientCertificate74

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_29700 :
    QLeadingProductBracket 1000000000000 29700 (1357632275753,1357632278972) := by
  have hc : qLeadingRoundedRun 29600 100 (1357632238693,1357632241904)=(1357632275753,1357632278972) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 29600 100 (1357632238693,1357632241904) (qLeadingProductBracket_29600)
  simpa only [hc] using h

theorem qLeadingProductBracket_29800 :
    QLeadingProductBracket 1000000000000 29800 (1357632307965,1357632311191) := by
  have hc : qLeadingRoundedRun 29700 100 (1357632275753,1357632278972)=(1357632307965,1357632311191) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 29700 100 (1357632275753,1357632278972) (qLeadingProductBracket_29700)
  simpa only [hc] using h

theorem qLeadingProductBracket_29900 :
    QLeadingProductBracket 1000000000000 29900 (1357632353670,1357632356906) := by
  have hc : qLeadingRoundedRun 29800 100 (1357632307965,1357632311191)=(1357632353670,1357632356906) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 29800 100 (1357632307965,1357632311191) (qLeadingProductBracket_29800)
  simpa only [hc] using h

theorem qLeadingProductBracket_30000 :
    QLeadingProductBracket 1000000000000 30000 (1357632385452,1357632388695) := by
  have hc : qLeadingRoundedRun 29900 100 (1357632353670,1357632356906)=(1357632385452,1357632388695) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 29900 100 (1357632353670,1357632356906) (qLeadingProductBracket_29900)
  simpa only [hc] using h

end TwinJacobsthal
