import TwinJacobsthal.QCoefficientCertificate90

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_36100 :
    QLeadingProductBracket 1000000000000 36100 (1357634602383,1357634606215) := by
  have hc : qLeadingRoundedRun 36000 100 (1357634571041,1357634574863)=(1357634602383,1357634606215) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 36000 100 (1357634571041,1357634574863) (qLeadingProductBracket_36000)
  simpa only [hc] using h

theorem qLeadingProductBracket_36200 :
    QLeadingProductBracket 1000000000000 36200 (1357634627316,1357634631156) := by
  have hc : qLeadingRoundedRun 36100 100 (1357634602383,1357634606215)=(1357634627316,1357634631156) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 36100 100 (1357634602383,1357634606215) (qLeadingProductBracket_36100)
  simpa only [hc] using h

theorem qLeadingProductBracket_36300 :
    QLeadingProductBracket 1000000000000 36300 (1357634658300,1357634662150) := by
  have hc : qLeadingRoundedRun 36200 100 (1357634627316,1357634631156)=(1357634658300,1357634662150) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 36200 100 (1357634627316,1357634631156) (qLeadingProductBracket_36200)
  simpa only [hc] using h

theorem qLeadingProductBracket_36400 :
    QLeadingProductBracket 1000000000000 36400 (1357634686041,1357634689900) := by
  have hc : qLeadingRoundedRun 36300 100 (1357634658300,1357634662150)=(1357634686041,1357634689900) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 36300 100 (1357634658300,1357634662150) (qLeadingProductBracket_36300)
  simpa only [hc] using h

end TwinJacobsthal
