import TwinJacobsthal.TwinProductCertificate65

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_26100 :
    TwinProductBracket 1000000000000 26100 (660164090695,660164093559) := by
  have hc : twinRoundedRun 26000 100 (660164098487,660164101343)=(660164090695,660164093559) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 26000 100 (660164098487,660164101343) (twinProductBracket_26000)
  simpa only [hc] using h

theorem twinProductBracket_26200 :
    TwinProductBracket 1000000000000 26200 (660164080067,660164082942) := by
  have hc : twinRoundedRun 26100 100 (660164090695,660164093559)=(660164080067,660164082942) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 26100 100 (660164090695,660164093559) (twinProductBracket_26100)
  simpa only [hc] using h

theorem twinProductBracket_26300 :
    TwinProductBracket 1000000000000 26300 (660164069521,660164072407) := by
  have hc : twinRoundedRun 26200 100 (660164080067,660164082942)=(660164069521,660164072407) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 26200 100 (660164080067,660164082942) (twinProductBracket_26200)
  simpa only [hc] using h

theorem twinProductBracket_26400 :
    TwinProductBracket 1000000000000 26400 (660164060010,660164062906) := by
  have hc : twinRoundedRun 26300 100 (660164069521,660164072407)=(660164060010,660164062906) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 26300 100 (660164069521,660164072407) (twinProductBracket_26300)
  simpa only [hc] using h

end TwinJacobsthal
