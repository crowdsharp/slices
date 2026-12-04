import TwinJacobsthal.QCoefficientCertificate03

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_01300 :
    QLeadingProductBracket 1000000000000 1300 (1357262463234,1357262463443) := by
  have hc : qLeadingRoundedRun 1200 100 (1357223384682,1357223384876)=(1357262463234,1357262463443) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 1200 100 (1357223384682,1357223384876) (qLeadingProductBracket_01200)
  simpa only [hc] using h

theorem qLeadingProductBracket_01400 :
    QLeadingProductBracket 1000000000000 1400 (1357287401975,1357287402195) := by
  have hc : qLeadingRoundedRun 1300 100 (1357262463234,1357262463443)=(1357287401975,1357287402195) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 1300 100 (1357262463234,1357262463443) (qLeadingProductBracket_01300)
  simpa only [hc] using h

theorem qLeadingProductBracket_01500 :
    QLeadingProductBracket 1000000000000 1500 (1357320048972,1357320049209) := by
  have hc : qLeadingRoundedRun 1400 100 (1357287401975,1357287402195)=(1357320048972,1357320049209) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 1400 100 (1357287401975,1357287402195) (qLeadingProductBracket_01400)
  simpa only [hc] using h

theorem qLeadingProductBracket_01600 :
    QLeadingProductBracket 1000000000000 1600 (1357340268036,1357340268285) := by
  have hc : qLeadingRoundedRun 1500 100 (1357320048972,1357320049209)=(1357340268036,1357340268285) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 1500 100 (1357320048972,1357320049209) (qLeadingProductBracket_01500)
  simpa only [hc] using h

end TwinJacobsthal
