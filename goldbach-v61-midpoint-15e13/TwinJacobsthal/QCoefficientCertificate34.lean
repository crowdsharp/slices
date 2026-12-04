import TwinJacobsthal.QCoefficientCertificate33

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_13300 :
    QLeadingProductBracket 1000000000000 13300 (1357615185816,1357615187393) := by
  have hc : qLeadingRoundedRun 13200 100 (1357614977085,1357614978653)=(1357615185816,1357615187393) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 13200 100 (1357614977085,1357614978653) (qLeadingProductBracket_13200)
  simpa only [hc] using h

theorem qLeadingProductBracket_13400 :
    QLeadingProductBracket 1000000000000 13400 (1357615414350,1357615415937) := by
  have hc : qLeadingRoundedRun 13300 100 (1357615185816,1357615187393)=(1357615414350,1357615415937) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 13300 100 (1357615185816,1357615187393) (qLeadingProductBracket_13300)
  simpa only [hc] using h

theorem qLeadingProductBracket_13500 :
    QLeadingProductBracket 1000000000000 13500 (1357615661870,1357615663468) := by
  have hc : qLeadingRoundedRun 13400 100 (1357615414350,1357615415937)=(1357615661870,1357615663468) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 13400 100 (1357615414350,1357615415937) (qLeadingProductBracket_13400)
  simpa only [hc] using h

theorem qLeadingProductBracket_13600 :
    QLeadingProductBracket 1000000000000 13600 (1357615839150,1357615840756) := by
  have hc : qLeadingRoundedRun 13500 100 (1357615661870,1357615663468)=(1357615839150,1357615840756) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 13500 100 (1357615661870,1357615663468) (qLeadingProductBracket_13500)
  simpa only [hc] using h

end TwinJacobsthal
