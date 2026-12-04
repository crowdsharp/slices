import TwinJacobsthal.QCoefficientCertificate87

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_34900 :
    QLeadingProductBracket 1000000000000 34900 (1357634250342,1357634254065) := by
  have hc : qLeadingRoundedRun 34800 100 (1357634216818,1357634220531)=(1357634250342,1357634254065) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 34800 100 (1357634216818,1357634220531) (qLeadingProductBracket_34800)
  simpa only [hc] using h

theorem qLeadingProductBracket_35000 :
    QLeadingProductBracket 1000000000000 35000 (1357634273684,1357634277414) := by
  have hc : qLeadingRoundedRun 34900 100 (1357634250342,1357634254065)=(1357634273684,1357634277414) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 34900 100 (1357634250342,1357634254065) (qLeadingProductBracket_34900)
  simpa only [hc] using h

theorem qLeadingProductBracket_35100 :
    QLeadingProductBracket 1000000000000 35100 (1357634306808,1357634310548) := by
  have hc : qLeadingRoundedRun 35000 100 (1357634273684,1357634277414)=(1357634306808,1357634310548) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 35000 100 (1357634273684,1357634277414) (qLeadingProductBracket_35000)
  simpa only [hc] using h

theorem qLeadingProductBracket_35200 :
    QLeadingProductBracket 1000000000000 35200 (1357634336493,1357634340242) := by
  have hc : qLeadingRoundedRun 35100 100 (1357634306808,1357634310548)=(1357634336493,1357634340242) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 35100 100 (1357634306808,1357634310548) (qLeadingProductBracket_35100)
  simpa only [hc] using h

end TwinJacobsthal
