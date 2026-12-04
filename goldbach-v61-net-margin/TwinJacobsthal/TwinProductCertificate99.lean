import TwinJacobsthal.TwinProductCertificate98

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_39300 :
    TwinProductBracket 1000000000000 39300 (660163271409,660163275541) := by
  have hc : twinRoundedRun 39200 100 (660163275273,660163279396)=(660163271409,660163275541) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 39200 100 (660163275273,660163279396) (twinProductBracket_39200)
  simpa only [hc] using h

theorem twinProductBracket_39400 :
    TwinProductBracket 1000000000000 39400 (660163266287,660163270431) := by
  have hc : twinRoundedRun 39300 100 (660163271409,660163275541)=(660163266287,660163270431) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 39300 100 (660163271409,660163275541) (twinProductBracket_39300)
  simpa only [hc] using h

theorem twinProductBracket_39500 :
    TwinProductBracket 1000000000000 39500 (660163263313,660163267464) := by
  have hc : twinRoundedRun 39400 100 (660163266287,660163270431)=(660163263313,660163267464) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 39400 100 (660163266287,660163270431) (twinProductBracket_39400)
  simpa only [hc] using h

theorem twinProductBracket_39600 :
    TwinProductBracket 1000000000000 39600 (660163259508,660163263668) := by
  have hc : twinRoundedRun 39500 100 (660163263313,660163267464)=(660163259508,660163263668) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 39500 100 (660163263313,660163267464) (twinProductBracket_39500)
  simpa only [hc] using h

end TwinJacobsthal
