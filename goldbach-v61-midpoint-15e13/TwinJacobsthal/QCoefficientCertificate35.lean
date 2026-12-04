import TwinJacobsthal.QCoefficientCertificate34

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_13700 :
    QLeadingProductBracket 1000000000000 13700 (1357616101030,1357616102648) := by
  have hc : qLeadingRoundedRun 13600 100 (1357615839150,1357615840756)=(1357616101030,1357616102648) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 13600 100 (1357615839150,1357615840756) (qLeadingProductBracket_13600)
  simpa only [hc] using h

theorem qLeadingProductBracket_13800 :
    QLeadingProductBracket 1000000000000 13800 (1357616359574,1357616361204) := by
  have hc : qLeadingRoundedRun 13700 100 (1357616101030,1357616102648)=(1357616359574,1357616361204) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 13700 100 (1357616101030,1357616102648) (qLeadingProductBracket_13700)
  simpa only [hc] using h

theorem qLeadingProductBracket_13900 :
    QLeadingProductBracket 1000000000000 13900 (1357616550582,1357616552221) := by
  have hc : qLeadingRoundedRun 13800 100 (1357616359574,1357616361204)=(1357616550582,1357616552221) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 13800 100 (1357616359574,1357616361204) (qLeadingProductBracket_13800)
  simpa only [hc] using h

theorem qLeadingProductBracket_14000 :
    QLeadingProductBracket 1000000000000 14000 (1357616781157,1357616782807) := by
  have hc : qLeadingRoundedRun 13900 100 (1357616550582,1357616552221)=(1357616781157,1357616782807) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 13900 100 (1357616550582,1357616552221) (qLeadingProductBracket_13900)
  simpa only [hc] using h

end TwinJacobsthal
