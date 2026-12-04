import TwinJacobsthal.QCoefficientCertificate09

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_03700 :
    QLeadingProductBracket 1000000000000 3700 (1357524845908,1357524846422) := by
  have hc : qLeadingRoundedRun 3600 100 (1357520868584,1357520869085)=(1357524845908,1357524846422) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 3600 100 (1357520868584,1357520869085) (qLeadingProductBracket_03600)
  simpa only [hc] using h

theorem qLeadingProductBracket_03800 :
    QLeadingProductBracket 1000000000000 3800 (1357528323437,1357528323963) := by
  have hc : qLeadingRoundedRun 3700 100 (1357524845908,1357524846422)=(1357528323437,1357528323963) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 3700 100 (1357524845908,1357524846422) (qLeadingProductBracket_03700)
  simpa only [hc] using h

theorem qLeadingProductBracket_03900 :
    QLeadingProductBracket 1000000000000 3900 (1357531347987,1357531348524) := by
  have hc : qLeadingRoundedRun 3800 100 (1357528323437,1357528323963)=(1357531347987,1357531348524) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 3800 100 (1357528323437,1357528323963) (qLeadingProductBracket_03800)
  simpa only [hc] using h

theorem qLeadingProductBracket_04000 :
    QLeadingProductBracket 1000000000000 4000 (1357534242233,1357534242781) := by
  have hc : qLeadingRoundedRun 3900 100 (1357531347987,1357531348524)=(1357534242233,1357534242781) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 3900 100 (1357531347987,1357531348524) (qLeadingProductBracket_03900)
  simpa only [hc] using h

end TwinJacobsthal
