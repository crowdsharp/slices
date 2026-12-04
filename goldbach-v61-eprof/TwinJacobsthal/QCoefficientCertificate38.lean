import TwinJacobsthal.QCoefficientCertificate37

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_14900 :
    QLeadingProductBracket 1000000000000 14900 (1357618607156,1357618608900) := by
  have hc : qLeadingRoundedRun 14800 100 (1357618385708,1357618387440)=(1357618607156,1357618608900) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 14800 100 (1357618385708,1357618387440) (qLeadingProductBracket_14800)
  simpa only [hc] using h

theorem qLeadingProductBracket_15000 :
    QLeadingProductBracket 1000000000000 15000 (1357618752946,1357618754698) := by
  have hc : qLeadingRoundedRun 14900 100 (1357618607156,1357618608900)=(1357618752946,1357618754698) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 14900 100 (1357618607156,1357618608900) (qLeadingProductBracket_14900)
  simpa only [hc] using h

theorem qLeadingProductBracket_15100 :
    QLeadingProductBracket 1000000000000 15100 (1357618914667,1357618916428) := by
  have hc : qLeadingRoundedRun 15000 100 (1357618752946,1357618754698)=(1357618914667,1357618916428) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 15000 100 (1357618752946,1357618754698) (qLeadingProductBracket_15000)
  simpa only [hc] using h

theorem qLeadingProductBracket_15200 :
    QLeadingProductBracket 1000000000000 15200 (1357619127617,1357619129390) := by
  have hc : qLeadingRoundedRun 15100 100 (1357618914667,1357618916428)=(1357619127617,1357619129390) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 15100 100 (1357618914667,1357618916428) (qLeadingProductBracket_15100)
  simpa only [hc] using h

end TwinJacobsthal
