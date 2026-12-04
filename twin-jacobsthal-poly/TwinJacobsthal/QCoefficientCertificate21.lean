import TwinJacobsthal.QCoefficientCertificate20

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_08100 :
    QLeadingProductBracket 1000000000000 8100 (1357593874134,1357593875150) := by
  have hc : qLeadingRoundedRun 8000 100 (1357593183601,1357593184606)=(1357593874134,1357593875150) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 8000 100 (1357593183601,1357593184606) (qLeadingProductBracket_08000)
  simpa only [hc] using h

theorem qLeadingProductBracket_08200 :
    QLeadingProductBracket 1000000000000 8200 (1357594487849,1357594488875) := by
  have hc : qLeadingRoundedRun 8100 100 (1357593874134,1357593875150)=(1357594487849,1357594488875) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 8100 100 (1357593874134,1357593875150) (qLeadingProductBracket_08100)
  simpa only [hc] using h

theorem qLeadingProductBracket_08300 :
    QLeadingProductBracket 1000000000000 8300 (1357595324731,1357595325771) := by
  have hc : qLeadingRoundedRun 8200 100 (1357594487849,1357594488875)=(1357595324731,1357595325771) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 8200 100 (1357594487849,1357594488875) (qLeadingProductBracket_08200)
  simpa only [hc] using h

theorem qLeadingProductBracket_08400 :
    QLeadingProductBracket 1000000000000 8400 (1357595849883,1357595850932) := by
  have hc : qLeadingRoundedRun 8300 100 (1357595324731,1357595325771)=(1357595849883,1357595850932) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 8300 100 (1357595324731,1357595325771) (qLeadingProductBracket_08300)
  simpa only [hc] using h

end TwinJacobsthal
