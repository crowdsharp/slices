import TwinJacobsthal.QCoefficientCertificate54

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_21700 :
    QLeadingProductBracket 1000000000000 21700 (1357627288717,1357627291149) := by
  have hc : qLeadingRoundedRun 21600 100 (1357627210437,1357627212860)=(1357627288717,1357627291149) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 21600 100 (1357627210437,1357627212860) (qLeadingProductBracket_21600)
  simpa only [hc] using h

theorem qLeadingProductBracket_21800 :
    QLeadingProductBracket 1000000000000 21800 (1357627383421,1357627385864) := by
  have hc : qLeadingRoundedRun 21700 100 (1357627288717,1357627291149)=(1357627383421,1357627385864) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 21700 100 (1357627288717,1357627291149) (qLeadingProductBracket_21700)
  simpa only [hc] using h

theorem qLeadingProductBracket_21900 :
    QLeadingProductBracket 1000000000000 21900 (1357627477269,1357627479723) := by
  have hc : qLeadingRoundedRun 21800 100 (1357627383421,1357627385864)=(1357627477269,1357627479723) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 21800 100 (1357627383421,1357627385864) (qLeadingProductBracket_21800)
  simpa only [hc] using h

theorem qLeadingProductBracket_22000 :
    QLeadingProductBracket 1000000000000 22000 (1357627544859,1357627547321) := by
  have hc : qLeadingRoundedRun 21900 100 (1357627477269,1357627479723)=(1357627544859,1357627547321) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 21900 100 (1357627477269,1357627479723) (qLeadingProductBracket_21900)
  simpa only [hc] using h

end TwinJacobsthal
