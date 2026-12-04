import TwinJacobsthal.QCoefficientCertificate84

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_33700 :
    QLeadingProductBracket 1000000000000 33700 (1357633845312,1357633848918) := by
  have hc : qLeadingRoundedRun 33600 100 (1357633809307,1357633812903)=(1357633845312,1357633848918) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 33600 100 (1357633809307,1357633812903) (qLeadingProductBracket_33600)
  simpa only [hc] using h

theorem qLeadingProductBracket_33800 :
    QLeadingProductBracket 1000000000000 33800 (1357633888208,1357633891826) := by
  have hc : qLeadingRoundedRun 33700 100 (1357633845312,1357633848918)=(1357633888208,1357633891826) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 33700 100 (1357633845312,1357633848918) (qLeadingProductBracket_33700)
  simpa only [hc] using h

theorem qLeadingProductBracket_33900 :
    QLeadingProductBracket 1000000000000 33900 (1357633923750,1357633927378) := by
  have hc : qLeadingRoundedRun 33800 100 (1357633888208,1357633891826)=(1357633923750,1357633927378) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 33800 100 (1357633888208,1357633891826) (qLeadingProductBracket_33800)
  simpa only [hc] using h

theorem qLeadingProductBracket_34000 :
    QLeadingProductBracket 1000000000000 34000 (1357633952022,1357633955658) := by
  have hc : qLeadingRoundedRun 33900 100 (1357633923750,1357633927378)=(1357633952022,1357633955658) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 33900 100 (1357633923750,1357633927378) (qLeadingProductBracket_33900)
  simpa only [hc] using h

end TwinJacobsthal
