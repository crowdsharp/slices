import TwinJacobsthal.TwinProductCertificate97

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_38900 :
    TwinProductBracket 1000000000000 38900 (660163288273,660163292366) := by
  have hc : twinRoundedRun 38800 100 (660163292215,660163296299)=(660163288273,660163292366) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 38800 100 (660163292215,660163296299) (twinProductBracket_38800)
  simpa only [hc] using h

theorem twinProductBracket_39000 :
    TwinProductBracket 1000000000000 39000 (660163283916,660163288019) := by
  have hc : twinRoundedRun 38900 100 (660163288273,660163292366)=(660163283916,660163288019) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 38900 100 (660163288273,660163292366) (twinProductBracket_38900)
  simpa only [hc] using h

theorem twinProductBracket_39100 :
    TwinProductBracket 1000000000000 39100 (660163280448,660163284559) := by
  have hc : twinRoundedRun 39000 100 (660163283916,660163288019)=(660163280448,660163284559) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 39000 100 (660163283916,660163288019) (twinProductBracket_39000)
  simpa only [hc] using h

theorem twinProductBracket_39200 :
    TwinProductBracket 1000000000000 39200 (660163275273,660163279396) := by
  have hc : twinRoundedRun 39100 100 (660163280448,660163284559)=(660163275273,660163279396) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 39100 100 (660163280448,660163284559) (twinProductBracket_39100)
  simpa only [hc] using h

end TwinJacobsthal
