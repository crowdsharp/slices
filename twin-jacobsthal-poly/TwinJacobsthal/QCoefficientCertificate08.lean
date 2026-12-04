import TwinJacobsthal.QCoefficientCertificate07

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_02900 :
    QLeadingProductBracket 1000000000000 2900 (1357488333056,1357488333473) := by
  have hc : qLeadingRoundedRun 2800 100 (1357482301852,1357482302257)=(1357488333056,1357488333473) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 2800 100 (1357482301852,1357482302257) (qLeadingProductBracket_02800)
  simpa only [hc] using h

theorem qLeadingProductBracket_03000 :
    QLeadingProductBracket 1000000000000 3000 (1357493496954,1357493497382) := by
  have hc : qLeadingRoundedRun 2900 100 (1357488333056,1357488333473)=(1357493496954,1357493497382) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 2900 100 (1357488333056,1357488333473) (qLeadingProductBracket_02900)
  simpa only [hc] using h

theorem qLeadingProductBracket_03100 :
    QLeadingProductBracket 1000000000000 3100 (1357498764374,1357498764814) := by
  have hc : qLeadingRoundedRun 3000 100 (1357493496954,1357493497382)=(1357498764374,1357498764814) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 3000 100 (1357493496954,1357493497382) (qLeadingProductBracket_03000)
  simpa only [hc] using h

theorem qLeadingProductBracket_03200 :
    QLeadingProductBracket 1000000000000 3200 (1357502859131,1357502859581) := by
  have hc : qLeadingRoundedRun 3100 100 (1357498764374,1357498764814)=(1357502859131,1357502859581) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 3100 100 (1357498764374,1357498764814) (qLeadingProductBracket_03100)
  simpa only [hc] using h

end TwinJacobsthal
