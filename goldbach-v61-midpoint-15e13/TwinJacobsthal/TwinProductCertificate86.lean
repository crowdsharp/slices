import TwinJacobsthal.TwinProductCertificate85

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_34100 :
    TwinProductBracket 1000000000000 34100 (660163514271,660163517911) := by
  have hc : twinRoundedRun 34000 100 (660163517694,660163521328)=(660163514271,660163517911) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 34000 100 (660163517694,660163521328) (twinProductBracket_34000)
  simpa only [hc] using h

theorem twinProductBracket_34200 :
    TwinProductBracket 1000000000000 34200 (660163509172,660163512821) := by
  have hc : twinRoundedRun 34100 100 (660163514271,660163517911)=(660163509172,660163512821) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 34100 100 (660163514271,660163517911) (twinProductBracket_34100)
  simpa only [hc] using h

theorem twinProductBracket_34300 :
    TwinProductBracket 1000000000000 34300 (660163502975,660163506635) := by
  have hc : twinRoundedRun 34200 100 (660163509172,660163512821)=(660163502975,660163506635) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 34200 100 (660163509172,660163512821) (twinProductBracket_34200)
  simpa only [hc] using h

theorem twinProductBracket_34400 :
    TwinProductBracket 1000000000000 34400 (660163496811,660163500482) := by
  have hc : twinRoundedRun 34300 100 (660163502975,660163506635)=(660163496811,660163500482) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 34300 100 (660163502975,660163506635) (twinProductBracket_34300)
  simpa only [hc] using h

end TwinJacobsthal
