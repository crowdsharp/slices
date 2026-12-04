import TwinJacobsthal.QCoefficientCertificate42

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_16900 :
    QLeadingProductBracket 1000000000000 16900 (1357621883788,1357621885734) := by
  have hc : qLeadingRoundedRun 16800 100 (1357621754697,1357621756634)=(1357621883788,1357621885734) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 16800 100 (1357621754697,1357621756634) (qLeadingProductBracket_16800)
  simpa only [hc] using h

theorem qLeadingProductBracket_17000 :
    QLeadingProductBracket 1000000000000 17000 (1357622053964,1357622055922) := by
  have hc : qLeadingRoundedRun 16900 100 (1357621883788,1357621885734)=(1357622053964,1357622055922) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 16900 100 (1357621883788,1357621885734) (qLeadingProductBracket_16900)
  simpa only [hc] using h

theorem qLeadingProductBracket_17100 :
    QLeadingProductBracket 1000000000000 17100 (1357622208110,1357622210079) := by
  have hc : qLeadingRoundedRun 17000 100 (1357622053964,1357622055922)=(1357622208110,1357622210079) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 17000 100 (1357622053964,1357622055922) (qLeadingProductBracket_17000)
  simpa only [hc] using h

theorem qLeadingProductBracket_17200 :
    QLeadingProductBracket 1000000000000 17200 (1357622332702,1357622334680) := by
  have hc : qLeadingRoundedRun 17100 100 (1357622208110,1357622210079)=(1357622332702,1357622334680) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 17100 100 (1357622208110,1357622210079) (qLeadingProductBracket_17100)
  simpa only [hc] using h

end TwinJacobsthal
