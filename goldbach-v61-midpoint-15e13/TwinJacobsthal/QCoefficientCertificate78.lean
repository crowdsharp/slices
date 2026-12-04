import TwinJacobsthal.QCoefficientCertificate77

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_30900 :
    QLeadingProductBracket 1000000000000 30900 (1357632767556,1357632770886) := by
  have hc : qLeadingRoundedRun 30800 100 (1357632711918,1357632715235)=(1357632767556,1357632770886) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 30800 100 (1357632711918,1357632715235) (qLeadingProductBracket_30800)
  simpa only [hc] using h

theorem qLeadingProductBracket_31000 :
    QLeadingProductBracket 1000000000000 31000 (1357632801568,1357632804906) := by
  have hc : qLeadingRoundedRun 30900 100 (1357632767556,1357632770886)=(1357632801568,1357632804906) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 30900 100 (1357632767556,1357632770886) (qLeadingProductBracket_30900)
  simpa only [hc] using h

theorem qLeadingProductBracket_31100 :
    QLeadingProductBracket 1000000000000 31100 (1357632843800,1357632847148) := by
  have hc : qLeadingRoundedRun 31000 100 (1357632801568,1357632804906)=(1357632843800,1357632847148) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 31000 100 (1357632801568,1357632804906) (qLeadingProductBracket_31000)
  simpa only [hc] using h

theorem qLeadingProductBracket_31200 :
    QLeadingProductBracket 1000000000000 31200 (1357632894134,1357632897494) := by
  have hc : qLeadingRoundedRun 31100 100 (1357632843800,1357632847148)=(1357632894134,1357632897494) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 31100 100 (1357632843800,1357632847148) (qLeadingProductBracket_31100)
  simpa only [hc] using h

end TwinJacobsthal
