import TwinJacobsthal.QCoefficientCertificate55

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_22100 :
    QLeadingProductBracket 1000000000000 22100 (1357627653745,1357627656220) := by
  have hc : qLeadingRoundedRun 22000 100 (1357627544859,1357627547321)=(1357627653745,1357627656220) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 22000 100 (1357627544859,1357627547321) (qLeadingProductBracket_22000)
  simpa only [hc] using h

theorem qLeadingProductBracket_22200 :
    QLeadingProductBracket 1000000000000 22200 (1357627753378,1357627755865) := by
  have hc : qLeadingRoundedRun 22100 100 (1357627653745,1357627656220)=(1357627753378,1357627755865) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 22100 100 (1357627653745,1357627656220) (qLeadingProductBracket_22100)
  simpa only [hc] using h

theorem qLeadingProductBracket_22300 :
    QLeadingProductBracket 1000000000000 22300 (1357627827301,1357627829797) := by
  have hc : qLeadingRoundedRun 22200 100 (1357627753378,1357627755865)=(1357627827301,1357627829797) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 22200 100 (1357627753378,1357627755865) (qLeadingProductBracket_22200)
  simpa only [hc] using h

theorem qLeadingProductBracket_22400 :
    QLeadingProductBracket 1000000000000 22400 (1357627900639,1357627903144) := by
  have hc : qLeadingRoundedRun 22300 100 (1357627827301,1357627829797)=(1357627900639,1357627903144) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 22300 100 (1357627827301,1357627829797) (qLeadingProductBracket_22300)
  simpa only [hc] using h

end TwinJacobsthal
