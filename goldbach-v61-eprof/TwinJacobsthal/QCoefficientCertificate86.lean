import TwinJacobsthal.QCoefficientCertificate85

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_34100 :
    QLeadingProductBracket 1000000000000 34100 (1357633973109,1357633976751) := by
  have hc : qLeadingRoundedRun 34000 100 (1357633952022,1357633955658)=(1357633973109,1357633976751) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 34000 100 (1357633952022,1357633955658) (qLeadingProductBracket_34000)
  simpa only [hc] using h

theorem qLeadingProductBracket_34200 :
    QLeadingProductBracket 1000000000000 34200 (1357634004540,1357634008191) := by
  have hc : qLeadingRoundedRun 34100 100 (1357633973109,1357633976751)=(1357634004540,1357634008191) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 34100 100 (1357633973109,1357633976751) (qLeadingProductBracket_34100)
  simpa only [hc] using h

theorem qLeadingProductBracket_34300 :
    QLeadingProductBracket 1000000000000 34300 (1357634042724,1357634046386) := by
  have hc : qLeadingRoundedRun 34200 100 (1357634004540,1357634008191)=(1357634042724,1357634046386) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 34200 100 (1357634004540,1357634008191) (qLeadingProductBracket_34200)
  simpa only [hc] using h

theorem qLeadingProductBracket_34400 :
    QLeadingProductBracket 1000000000000 34400 (1357634080714,1357634084387) := by
  have hc : qLeadingRoundedRun 34300 100 (1357634042724,1357634046386)=(1357634080714,1357634084387) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 34300 100 (1357634042724,1357634046386) (qLeadingProductBracket_34300)
  simpa only [hc] using h

end TwinJacobsthal
