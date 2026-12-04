import TwinJacobsthal.TwinProductCertificate18

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_07300 :
    TwinProductBracket 1000000000000 7300 (660170999730,660171000656) := by
  have hc : twinRoundedRun 7200 100 (660171138322,660171139237)=(660170999730,660171000656) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 7200 100 (660171138322,660171139237) (twinProductBracket_07200)
  simpa only [hc] using h

theorem twinProductBracket_07400 :
    TwinProductBracket 1000000000000 7400 (660170889419,660170890354) := by
  have hc : twinRoundedRun 7300 100 (660170999730,660171000656)=(660170889419,660170890354) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 7300 100 (660170999730,660171000656) (twinProductBracket_07300)
  simpa only [hc] using h

theorem twinProductBracket_07500 :
    TwinProductBracket 1000000000000 7500 (660170758887,660170759833) := by
  have hc : twinRoundedRun 7400 100 (660170889419,660170890354)=(660170758887,660170759833) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 7400 100 (660170889419,660170890354) (twinProductBracket_07400)
  simpa only [hc] using h

theorem twinProductBracket_07600 :
    TwinProductBracket 1000000000000 7600 (660170585208,660170586169) := by
  have hc : twinRoundedRun 7500 100 (660170758887,660170759833)=(660170585208,660170586169) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 7500 100 (660170758887,660170759833) (twinProductBracket_07500)
  simpa only [hc] using h

end TwinJacobsthal
