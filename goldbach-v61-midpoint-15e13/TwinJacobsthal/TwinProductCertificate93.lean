import TwinJacobsthal.TwinProductCertificate92

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_36900 :
    TwinProductBracket 1000000000000 36900 (660163373503,660163377411) := by
  have hc : twinRoundedRun 36800 100 (660163377881,660163381780)=(660163373503,660163377411) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 36800 100 (660163377881,660163381780) (twinProductBracket_36800)
  simpa only [hc] using h

theorem twinProductBracket_37000 :
    TwinProductBracket 1000000000000 37000 (660163368176,660163372095) := by
  have hc : twinRoundedRun 36900 100 (660163373503,660163377411)=(660163368176,660163372095) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 36900 100 (660163373503,660163377411) (twinProductBracket_36900)
  simpa only [hc] using h

theorem twinProductBracket_37100 :
    TwinProductBracket 1000000000000 37100 (660163363362,660163367291) := by
  have hc : twinRoundedRun 37000 100 (660163368176,660163372095)=(660163363362,660163367291) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 37000 100 (660163368176,660163372095) (twinProductBracket_37000)
  simpa only [hc] using h

theorem twinProductBracket_37200 :
    TwinProductBracket 1000000000000 37200 (660163359532,660163363469) := by
  have hc : twinRoundedRun 37100 100 (660163363362,660163367291)=(660163359532,660163363469) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 37100 100 (660163363362,660163367291) (twinProductBracket_37100)
  simpa only [hc] using h

end TwinJacobsthal
