import TwinJacobsthal.TwinProductCertificate75

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_30100 :
    TwinProductBracket 1000000000000 30100 (660163765271,660163768521) := by
  have hc : twinRoundedRun 30000 100 (660163771854,660163775095)=(660163765271,660163768521) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 30000 100 (660163771854,660163775095) (twinProductBracket_30000)
  simpa only [hc] using h

theorem twinProductBracket_30200 :
    TwinProductBracket 1000000000000 30200 (660163756547,660163759809) := by
  have hc : twinRoundedRun 30100 100 (660163765271,660163768521)=(660163756547,660163759809) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 30100 100 (660163765271,660163768521) (twinProductBracket_30100)
  simpa only [hc] using h

theorem twinProductBracket_30300 :
    TwinProductBracket 1000000000000 30300 (660163750048,660163753319) := by
  have hc : twinRoundedRun 30200 100 (660163756547,660163759809)=(660163750048,660163753319) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 30200 100 (660163756547,660163759809) (twinProductBracket_30200)
  simpa only [hc] using h

theorem twinProductBracket_30400 :
    TwinProductBracket 1000000000000 30400 (660163743591,660163746871) := by
  have hc : twinRoundedRun 30300 100 (660163750048,660163753319)=(660163743591,660163746871) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 30300 100 (660163750048,660163753319) (twinProductBracket_30300)
  simpa only [hc] using h

end TwinJacobsthal
