import TwinJacobsthal.TwinProductCertificate83

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_33300 :
    TwinProductBracket 1000000000000 33300 (660163560929,660163564489) := by
  have hc : twinRoundedRun 33200 100 (660163564516,660163568070)=(660163560929,660163564489) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 33200 100 (660163564516,660163568070) (twinProductBracket_33200)
  simpa only [hc] using h

theorem twinProductBracket_33400 :
    TwinProductBracket 1000000000000 33400 (660163553797,660163557369) := by
  have hc : twinRoundedRun 33300 100 (660163560929,660163564489)=(660163553797,660163557369) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 33300 100 (660163560929,660163564489) (twinProductBracket_33300)
  simpa only [hc] using h

theorem twinProductBracket_33500 :
    TwinProductBracket 1000000000000 33500 (660163547892,660163551474) := by
  have hc : twinRoundedRun 33400 100 (660163553797,660163557369)=(660163547892,660163551474) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 33400 100 (660163553797,660163557369) (twinProductBracket_33400)
  simpa only [hc] using h

theorem twinProductBracket_33600 :
    TwinProductBracket 1000000000000 33600 (660163540850,660163544444) := by
  have hc : twinRoundedRun 33500 100 (660163547892,660163551474)=(660163540850,660163544444) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 33500 100 (660163547892,660163551474) (twinProductBracket_33500)
  simpa only [hc] using h

end TwinJacobsthal
