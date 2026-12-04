import TwinJacobsthal.TwinProductCertificate33

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_13300 :
    TwinProductBracket 1000000000000 13300 (660166560881,660166562456) := by
  have hc : twinRoundedRun 13200 100 (660166594722,660166596288)=(660166560881,660166562456) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 13200 100 (660166594722,660166596288) (twinProductBracket_13200)
  simpa only [hc] using h

theorem twinProductBracket_13400 :
    TwinProductBracket 1000000000000 13400 (660166523829,660166525414) := by
  have hc : twinRoundedRun 13300 100 (660166560881,660166562456)=(660166523829,660166525414) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 13300 100 (660166560881,660166562456) (twinProductBracket_13300)
  simpa only [hc] using h

theorem twinProductBracket_13500 :
    TwinProductBracket 1000000000000 13500 (660166483698,660166485294) := by
  have hc : twinRoundedRun 13400 100 (660166523829,660166525414)=(660166483698,660166485294) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 13400 100 (660166523829,660166525414) (twinProductBracket_13400)
  simpa only [hc] using h

theorem twinProductBracket_13600 :
    TwinProductBracket 1000000000000 13600 (660166454955,660166456559) := by
  have hc : twinRoundedRun 13500 100 (660166483698,660166485294)=(660166454955,660166456559) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 13500 100 (660166483698,660166485294) (twinProductBracket_13500)
  simpa only [hc] using h

end TwinJacobsthal
