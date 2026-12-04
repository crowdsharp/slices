import TwinJacobsthal.TwinProductCertificate88

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_35300 :
    TwinProductBracket 1000000000000 35300 (660163450519,660163454275) := by
  have hc : twinRoundedRun 35200 100 (660163455306,660163459053)=(660163450519,660163454275) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 35200 100 (660163455306,660163459053) (twinProductBracket_35200)
  simpa only [hc] using h

theorem twinProductBracket_35400 :
    TwinProductBracket 1000000000000 35400 (660163445757,660163449522) := by
  have hc : twinRoundedRun 35300 100 (660163450519,660163454275)=(660163445757,660163449522) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 35300 100 (660163450519,660163454275) (twinProductBracket_35300)
  simpa only [hc] using h

theorem twinProductBracket_35500 :
    TwinProductBracket 1000000000000 35500 (660163441020,660163444794) := by
  have hc : twinRoundedRun 35400 100 (660163445757,660163449522)=(660163441020,660163444794) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 35400 100 (660163445757,660163449522) (twinProductBracket_35400)
  simpa only [hc] using h

theorem twinProductBracket_35600 :
    TwinProductBracket 1000000000000 35600 (660163434222,660163438009) := by
  have hc : twinRoundedRun 35500 100 (660163441020,660163444794)=(660163434222,660163438009) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 35500 100 (660163441020,660163444794) (twinProductBracket_35500)
  simpa only [hc] using h

end TwinJacobsthal
