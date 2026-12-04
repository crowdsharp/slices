import TwinJacobsthal.QCoefficientCertificate96

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_38500 :
    QLeadingProductBracket 1000000000000 38500 (1357635259740,1357635263796) := by
  have hc : qLeadingRoundedRun 38400 100 (1357635243213,1357635247263)=(1357635259740,1357635263796) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 38400 100 (1357635243213,1357635247263) (qLeadingProductBracket_38400)
  simpa only [hc] using h

theorem qLeadingProductBracket_38600 :
    QLeadingProductBracket 1000000000000 38600 (1357635278916,1357635282979) := by
  have hc : qLeadingRoundedRun 38500 100 (1357635259740,1357635263796)=(1357635278916,1357635282979) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 38500 100 (1357635259740,1357635263796) (qLeadingProductBracket_38500)
  simpa only [hc] using h

theorem qLeadingProductBracket_38700 :
    QLeadingProductBracket 1000000000000 38700 (1357635311629,1357635315704) := by
  have hc : qLeadingRoundedRun 38600 100 (1357635278916,1357635282979)=(1357635311629,1357635315704) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 38600 100 (1357635278916,1357635282979) (qLeadingProductBracket_38600)
  simpa only [hc] using h

theorem qLeadingProductBracket_38800 :
    QLeadingProductBracket 1000000000000 38800 (1357635341473,1357635345559) := by
  have hc : qLeadingRoundedRun 38700 100 (1357635311629,1357635315704)=(1357635341473,1357635345559) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 38700 100 (1357635311629,1357635315704) (qLeadingProductBracket_38700)
  simpa only [hc] using h

end TwinJacobsthal
