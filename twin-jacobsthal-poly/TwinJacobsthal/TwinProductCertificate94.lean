import TwinJacobsthal.TwinProductCertificate93

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_37300 :
    TwinProductBracket 1000000000000 37300 (660163356196,660163360140) := by
  have hc : twinRoundedRun 37200 100 (660163359532,660163363469)=(660163356196,660163360140) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 37200 100 (660163359532,660163363469) (twinProductBracket_37200)
  simpa only [hc] using h

theorem twinProductBracket_37400 :
    TwinProductBracket 1000000000000 37400 (660163350510,660163354466) := by
  have hc : twinRoundedRun 37300 100 (660163356196,660163360140)=(660163350510,660163354466) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 37300 100 (660163356196,660163360140) (twinProductBracket_37300)
  simpa only [hc] using h

theorem twinProductBracket_37500 :
    TwinProductBracket 1000000000000 37500 (660163346743,660163350707) := by
  have hc : twinRoundedRun 37400 100 (660163350510,660163354466)=(660163346743,660163350707) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 37400 100 (660163350510,660163354466) (twinProductBracket_37400)
  simpa only [hc] using h

theorem twinProductBracket_37600 :
    TwinProductBracket 1000000000000 37600 (660163339711,660163343690) := by
  have hc : twinRoundedRun 37500 100 (660163346743,660163350707)=(660163339711,660163343690) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 37500 100 (660163346743,660163350707) (twinProductBracket_37500)
  simpa only [hc] using h

end TwinJacobsthal
