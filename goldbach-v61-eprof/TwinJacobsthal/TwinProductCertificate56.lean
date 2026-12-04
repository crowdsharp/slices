import TwinJacobsthal.TwinProductCertificate55

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_22100 :
    TwinProductBracket 1000000000000 22100 (660164539294,660164541767) := by
  have hc : twinRoundedRun 22000 100 (660164556951,660164559411)=(660164539294,660164541767) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 22000 100 (660164556951,660164559411) (twinProductBracket_22000)
  simpa only [hc] using h

theorem twinProductBracket_22200 :
    TwinProductBracket 1000000000000 22200 (660164523137,660164525622) := by
  have hc : twinRoundedRun 22100 100 (660164539294,660164541767)=(660164523137,660164525622) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 22100 100 (660164539294,660164541767) (twinProductBracket_22100)
  simpa only [hc] using h

theorem twinProductBracket_22300 :
    TwinProductBracket 1000000000000 22300 (660164511149,660164513643) := by
  have hc : twinRoundedRun 22200 100 (660164523137,660164525622)=(660164511149,660164513643) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 22200 100 (660164523137,660164525622) (twinProductBracket_22200)
  simpa only [hc] using h

theorem twinProductBracket_22400 :
    TwinProductBracket 1000000000000 22400 (660164499256,660164501759) := by
  have hc : twinRoundedRun 22300 100 (660164511149,660164513643)=(660164499256,660164501759) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 22300 100 (660164511149,660164513643) (twinProductBracket_22300)
  simpa only [hc] using h

end TwinJacobsthal
