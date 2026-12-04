import TwinJacobsthal.QCoefficientCertificate76

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_30500 :
    QLeadingProductBracket 1000000000000 30500 (1357632599178,1357632602469) := by
  have hc : qLeadingRoundedRun 30400 100 (1357632559669,1357632562951)=(1357632599178,1357632602469) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 30400 100 (1357632559669,1357632562951) (qLeadingProductBracket_30400)
  simpa only [hc] using h

theorem qLeadingProductBracket_30600 :
    QLeadingProductBracket 1000000000000 30600 (1357632638456,1357632641756) := by
  have hc : qLeadingRoundedRun 30500 100 (1357632599178,1357632602469)=(1357632638456,1357632641756) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 30500 100 (1357632599178,1357632602469) (qLeadingProductBracket_30500)
  simpa only [hc] using h

theorem qLeadingProductBracket_30700 :
    QLeadingProductBracket 1000000000000 30700 (1357632677442,1357632680751) := by
  have hc : qLeadingRoundedRun 30600 100 (1357632638456,1357632641756)=(1357632677442,1357632680751) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 30600 100 (1357632638456,1357632641756) (qLeadingProductBracket_30600)
  simpa only [hc] using h

theorem qLeadingProductBracket_30800 :
    QLeadingProductBracket 1000000000000 30800 (1357632711918,1357632715235) := by
  have hc : qLeadingRoundedRun 30700 100 (1357632677442,1357632680751)=(1357632711918,1357632715235) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 30700 100 (1357632677442,1357632680751) (qLeadingProductBracket_30700)
  simpa only [hc] using h

end TwinJacobsthal
