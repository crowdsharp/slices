import TwinJacobsthal.QCoefficientCertificate73

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_29300 :
    QLeadingProductBracket 1000000000000 29300 (1357632097791,1357632100972) := by
  have hc : qLeadingRoundedRun 29200 100 (1357632050163,1357632053334)=(1357632097791,1357632100972) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 29200 100 (1357632050163,1357632053334) (qLeadingProductBracket_29200)
  simpa only [hc] using h

theorem qLeadingProductBracket_29400 :
    QLeadingProductBracket 1000000000000 29400 (1357632149786,1357632152978) := by
  have hc : qLeadingRoundedRun 29300 100 (1357632097791,1357632100972)=(1357632149786,1357632152978) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 29300 100 (1357632097791,1357632100972) (qLeadingProductBracket_29300)
  simpa only [hc] using h

theorem qLeadingProductBracket_29500 :
    QLeadingProductBracket 1000000000000 29500 (1357632192077,1357632195278) := by
  have hc : qLeadingRoundedRun 29400 100 (1357632149786,1357632152978)=(1357632192077,1357632195278) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 29400 100 (1357632149786,1357632152978) (qLeadingProductBracket_29400)
  simpa only [hc] using h

theorem qLeadingProductBracket_29600 :
    QLeadingProductBracket 1000000000000 29600 (1357632238693,1357632241904) := by
  have hc : qLeadingRoundedRun 29500 100 (1357632192077,1357632195278)=(1357632238693,1357632241904) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 29500 100 (1357632192077,1357632195278) (qLeadingProductBracket_29500)
  simpa only [hc] using h

end TwinJacobsthal
