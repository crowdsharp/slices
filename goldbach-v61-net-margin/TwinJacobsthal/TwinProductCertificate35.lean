import TwinJacobsthal.TwinProductCertificate34

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_13700 :
    TwinProductBracket 1000000000000 13700 (660166412497,660166414113) := by
  have hc : twinRoundedRun 13600 100 (660166454955,660166456559)=(660166412497,660166414113) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 13600 100 (660166454955,660166456559) (twinProductBracket_13600)
  simpa only [hc] using h

theorem twinProductBracket_13800 :
    TwinProductBracket 1000000000000 13800 (660166370579,660166372207) := by
  have hc : twinRoundedRun 13700 100 (660166412497,660166414113)=(660166370579,660166372207) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 13700 100 (660166412497,660166414113) (twinProductBracket_13700)
  simpa only [hc] using h

theorem twinProductBracket_13900 :
    TwinProductBracket 1000000000000 13900 (660166339611,660166341248) := by
  have hc : twinRoundedRun 13800 100 (660166370579,660166372207)=(660166339611,660166341248) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 13800 100 (660166370579,660166372207) (twinProductBracket_13800)
  simpa only [hc] using h

theorem twinProductBracket_14000 :
    TwinProductBracket 1000000000000 14000 (660166302227,660166303875) := by
  have hc : twinRoundedRun 13900 100 (660166339611,660166341248)=(660166302227,660166303875) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 13900 100 (660166339611,660166341248) (twinProductBracket_13900)
  simpa only [hc] using h

end TwinJacobsthal
