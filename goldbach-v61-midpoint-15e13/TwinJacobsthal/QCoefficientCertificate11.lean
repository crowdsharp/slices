import TwinJacobsthal.QCoefficientCertificate10

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qLeadingProductBracket_04100 :
    QLeadingProductBracket 1000000000000 4100 (1357537976230,1357537976793) := by
  have hc : qLeadingRoundedRun 4000 100 (1357534242233,1357534242781)=(1357537976230,1357537976793) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 4000 100 (1357534242233,1357534242781) (qLeadingProductBracket_04000)
  simpa only [hc] using h

theorem qLeadingProductBracket_04200 :
    QLeadingProductBracket 1000000000000 4200 (1357540112369,1357540112941) := by
  have hc : qLeadingRoundedRun 4100 100 (1357537976230,1357537976793)=(1357540112369,1357540112941) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 4100 100 (1357537976230,1357537976793) (qLeadingProductBracket_04100)
  simpa only [hc] using h

theorem qLeadingProductBracket_04300 :
    QLeadingProductBracket 1000000000000 4300 (1357543723330,1357543723918) := by
  have hc : qLeadingRoundedRun 4200 100 (1357540112369,1357540112941)=(1357543723330,1357543723918) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 4200 100 (1357540112369,1357540112941) (qLeadingProductBracket_04200)
  simpa only [hc] using h

theorem qLeadingProductBracket_04400 :
    QLeadingProductBracket 1000000000000 4400 (1357545652635,1357545653232) := by
  have hc : qLeadingRoundedRun 4300 100 (1357543723330,1357543723918)=(1357545652635,1357545653232) := by decide +kernel
  have h := qLeadingRoundedRun_sound 1000000000000 4300 100 (1357543723330,1357543723918) (qLeadingProductBracket_04300)
  simpa only [hc] using h

end TwinJacobsthal
