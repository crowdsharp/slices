import TwinJacobsthal.TwinProductCertificate72

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_28900 :
    TwinProductBracket 1000000000000 28900 (660163848161,660163851302) := by
  have hc : twinRoundedRun 28800 100 (660163855308,660163858440)=(660163848161,660163851302) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 28800 100 (660163855308,660163858440) (twinProductBracket_28800)
  simpa only [hc] using h

theorem twinProductBracket_29000 :
    TwinProductBracket 1000000000000 29000 (660163841849,660163844998) := by
  have hc : twinRoundedRun 28900 100 (660163848161,660163851302)=(660163841849,660163844998) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 28900 100 (660163848161,660163851302) (twinProductBracket_28900)
  simpa only [hc] using h

theorem twinProductBracket_29100 :
    TwinProductBracket 1000000000000 29100 (660163834798,660163837956) := by
  have hc : twinRoundedRun 29000 100 (660163841849,660163844998)=(660163834798,660163837956) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 29000 100 (660163841849,660163844998) (twinProductBracket_29000)
  simpa only [hc] using h

theorem twinProductBracket_29200 :
    TwinProductBracket 1000000000000 29200 (660163826245,660163829414) := by
  have hc : twinRoundedRun 29100 100 (660163834798,660163837956)=(660163826245,660163829414) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 29100 100 (660163834798,660163837956) (twinProductBracket_29100)
  simpa only [hc] using h

end TwinJacobsthal
