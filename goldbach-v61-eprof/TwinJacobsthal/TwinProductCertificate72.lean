import TwinJacobsthal.TwinProductCertificate71

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_28500 :
    TwinProductBracket 1000000000000 28500 (660163884293,660163887389) := by
  have hc : twinRoundedRun 28400 100 (660163893273,660163896358)=(660163884293,660163887389) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 28400 100 (660163893273,660163896358) (twinProductBracket_28400)
  simpa only [hc] using h

theorem twinProductBracket_28600 :
    TwinProductBracket 1000000000000 28600 (660163874571,660163877679) := by
  have hc : twinRoundedRun 28500 100 (660163884293,660163887389)=(660163874571,660163877679) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 28500 100 (660163884293,660163887389) (twinProductBracket_28500)
  simpa only [hc] using h

theorem twinProductBracket_28700 :
    TwinProductBracket 1000000000000 28700 (660163863301,660163866423) := by
  have hc : twinRoundedRun 28600 100 (660163874571,660163877679)=(660163863301,660163866423) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 28600 100 (660163874571,660163877679) (twinProductBracket_28600)
  simpa only [hc] using h

theorem twinProductBracket_28800 :
    TwinProductBracket 1000000000000 28800 (660163855308,660163858440) := by
  have hc : twinRoundedRun 28700 100 (660163863301,660163866423)=(660163855308,660163858440) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 28700 100 (660163863301,660163866423) (twinProductBracket_28700)
  simpa only [hc] using h

end TwinJacobsthal
