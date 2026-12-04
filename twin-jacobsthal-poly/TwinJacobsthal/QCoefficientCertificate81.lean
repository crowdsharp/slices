import TwinJacobsthal.QCoefficientCertificate80

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_32100 :
    QLeadingProductBracket 1000000000000 32100 (1357633231667,1357633235110) := by
  have hc : qLeadingRoundedRun 32000 100 (1357633180144,1357633183574)=(1357633231667,1357633235110) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 32000 100 (1357633180144,1357633183574) (qLeadingProductBracket_32000)
  simpa only [hc] using h

theorem qLeadingProductBracket_32200 :
    QLeadingProductBracket 1000000000000 32200 (1357633267111,1357633270563) := by
  have hc : qLeadingRoundedRun 32100 100 (1357633231667,1357633235110)=(1357633267111,1357633270563) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 32100 100 (1357633231667,1357633235110) (qLeadingProductBracket_32100)
  simpa only [hc] using h

theorem qLeadingProductBracket_32300 :
    QLeadingProductBracket 1000000000000 32300 (1357633302352,1357633305813) := by
  have hc : qLeadingRoundedRun 32200 100 (1357633267111,1357633270563)=(1357633302352,1357633305813) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 32200 100 (1357633267111,1357633270563) (qLeadingProductBracket_32200)
  simpa only [hc] using h

theorem qLeadingProductBracket_32400 :
    QLeadingProductBracket 1000000000000 32400 (1357633352953,1357633356427) := by
  have hc : qLeadingRoundedRun 32300 100 (1357633302352,1357633305813)=(1357633352953,1357633356427) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 32300 100 (1357633302352,1357633305813) (qLeadingProductBracket_32300)
  simpa only [hc] using h

end TwinJacobsthal
