import TwinJacobsthal.TwinProductCertificate95

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_38100 :
    TwinProductBracket 1000000000000 38100 (660163321256,660163325275) := by
  have hc : twinRoundedRun 38000 100 (660163323995,660163328008)=(660163321256,660163325275) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 38000 100 (660163323995,660163328008) (twinProductBracket_38000)
  simpa only [hc] using h

theorem twinProductBracket_38200 :
    TwinProductBracket 1000000000000 38200 (660163317172,660163321200) := by
  have hc : twinRoundedRun 38100 100 (660163321256,660163325275)=(660163317172,660163321200) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 38100 100 (660163321256,660163325275) (twinProductBracket_38100)
  simpa only [hc] using h

theorem twinProductBracket_38300 :
    TwinProductBracket 1000000000000 38300 (660163312656,660163316694) := by
  have hc : twinRoundedRun 38200 100 (660163317172,660163321200)=(660163312656,660163316694) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 38200 100 (660163317172,660163321200) (twinProductBracket_38200)
  simpa only [hc] using h

theorem twinProductBracket_38400 :
    TwinProductBracket 1000000000000 38400 (660163308161,660163312209) := by
  have hc : twinRoundedRun 38300 100 (660163312656,660163316694)=(660163308161,660163312209) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 38300 100 (660163312656,660163316694) (twinProductBracket_38300)
  simpa only [hc] using h

end TwinJacobsthal
