import TwinJacobsthal.QCoefficientCertificate02

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_00900 :
    QLeadingProductBracket 1000000000000 900 (1357064072888,1357064073040) := by
  have hc : qLeadingRoundedRun 800 100 (1356978830210,1356978830347)=(1357064072888,1357064073040) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 800 100 (1356978830210,1356978830347) (qLeadingProductBracket_00800)
  simpa only [hc] using h

theorem qLeadingProductBracket_01000 :
    QLeadingProductBracket 1000000000000 1000 (1357127159233,1357127159399) := by
  have hc : qLeadingRoundedRun 900 100 (1357064072888,1357064073040)=(1357127159233,1357127159399) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 900 100 (1357064072888,1357064073040) (qLeadingProductBracket_00900)
  simpa only [hc] using h

theorem qLeadingProductBracket_01100 :
    QLeadingProductBracket 1000000000000 1100 (1357186234144,1357186234326) := by
  have hc : qLeadingRoundedRun 1000 100 (1357127159233,1357127159399)=(1357186234144,1357186234326) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 1000 100 (1357127159233,1357127159399) (qLeadingProductBracket_01000)
  simpa only [hc] using h

theorem qLeadingProductBracket_01200 :
    QLeadingProductBracket 1000000000000 1200 (1357223384682,1357223384876) := by
  have hc : qLeadingRoundedRun 1100 100 (1357186234144,1357186234326)=(1357223384682,1357223384876) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 1100 100 (1357186234144,1357186234326) (qLeadingProductBracket_01100)
  simpa only [hc] using h

end TwinJacobsthal
