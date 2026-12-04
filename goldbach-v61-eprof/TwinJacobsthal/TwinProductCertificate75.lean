import TwinJacobsthal.TwinProductCertificate74

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_29700 :
    TwinProductBracket 1000000000000 29700 (660163789650,660163792867) := by
  have hc : twinRoundedRun 29600 100 (660163795662,660163798871)=(660163789650,660163792867) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 29600 100 (660163795662,660163798871) (twinProductBracket_29600)
  simpa only [hc] using h

theorem twinProductBracket_29800 :
    TwinProductBracket 1000000000000 29800 (660163784425,660163787649) := by
  have hc : twinRoundedRun 29700 100 (660163789650,660163792867)=(660163784425,660163787649) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 29700 100 (660163789650,660163792867) (twinProductBracket_29700)
  simpa only [hc] using h

theorem twinProductBracket_29900 :
    TwinProductBracket 1000000000000 29900 (660163777011,660163780245) := by
  have hc : twinRoundedRun 29800 100 (660163784425,660163787649)=(660163777011,660163780245) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 29800 100 (660163784425,660163787649) (twinProductBracket_29800)
  simpa only [hc] using h

theorem twinProductBracket_30000 :
    TwinProductBracket 1000000000000 30000 (660163771854,660163775095) := by
  have hc : twinRoundedRun 29900 100 (660163777011,660163780245)=(660163771854,660163775095) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 29900 100 (660163777011,660163780245) (twinProductBracket_29900)
  simpa only [hc] using h

end TwinJacobsthal
