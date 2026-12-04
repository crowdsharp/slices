import TwinJacobsthal.QCoefficientCertificate58

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_23300 :
    QLeadingProductBracket 1000000000000 23300 (1357628610024,1357628612620) := by
  have hc : qLeadingRoundedRun 23200 100 (1357628534694,1357628537280)=(1357628610024,1357628612620) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 23200 100 (1357628534694,1357628537280) (qLeadingProductBracket_23200)
  simpa only [hc] using h

theorem qLeadingProductBracket_23400 :
    QLeadingProductBracket 1000000000000 23400 (1357628677268,1357628679873) := by
  have hc : qLeadingRoundedRun 23300 100 (1357628610024,1357628612620)=(1357628677268,1357628679873) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 23300 100 (1357628610024,1357628612620) (qLeadingProductBracket_23300)
  simpa only [hc] using h

theorem qLeadingProductBracket_23500 :
    QLeadingProductBracket 1000000000000 23500 (1357628721691,1357628724302) := by
  have hc : qLeadingRoundedRun 23400 100 (1357628677268,1357628679873)=(1357628721691,1357628724302) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 23400 100 (1357628677268,1357628679873) (qLeadingProductBracket_23400)
  simpa only [hc] using h

theorem qLeadingProductBracket_23600 :
    QLeadingProductBracket 1000000000000 23600 (1357628809759,1357628812382) := by
  have hc : qLeadingRoundedRun 23500 100 (1357628721691,1357628724302)=(1357628809759,1357628812382) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 23500 100 (1357628721691,1357628724302) (qLeadingProductBracket_23500)
  simpa only [hc] using h

end TwinJacobsthal
