import TwinJacobsthal.QCoefficientCertificate19

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_07700 :
    QLeadingProductBracket 1000000000000 7700 (1357591198055,1357591199030) := by
  have hc : qLeadingRoundedRun 7600 100 (1357590363954,1357590364917)=(1357591198055,1357591199030) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 7600 100 (1357590363954,1357590364917) (qLeadingProductBracket_07600)
  simpa only [hc] using h

theorem qLeadingProductBracket_07800 :
    QLeadingProductBracket 1000000000000 7800 (1357591876891,1357591877876) := by
  have hc : qLeadingRoundedRun 7700 100 (1357591198055,1357591199030)=(1357591876891,1357591877876) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 7700 100 (1357591198055,1357591199030) (qLeadingProductBracket_07700)
  simpa only [hc] using h

theorem qLeadingProductBracket_07900 :
    QLeadingProductBracket 1000000000000 7900 (1357592537178,1357592538173) := by
  have hc : qLeadingRoundedRun 7800 100 (1357591876891,1357591877876)=(1357592537178,1357592538173) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 7800 100 (1357591876891,1357591877876) (qLeadingProductBracket_07800)
  simpa only [hc] using h

theorem qLeadingProductBracket_08000 :
    QLeadingProductBracket 1000000000000 8000 (1357593183601,1357593184606) := by
  have hc : qLeadingRoundedRun 7900 100 (1357592537178,1357592538173)=(1357593183601,1357593184606) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 7900 100 (1357592537178,1357592538173) (qLeadingProductBracket_07900)
  simpa only [hc] using h

end TwinJacobsthal
