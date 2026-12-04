import TwinJacobsthal.TwinProductCertificate42

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_16900 :
    TwinProductBracket 1000000000000 16900 (660165474904,660165476848) := by
  have hc : twinRoundedRun 16800 100 (660165495835,660165497770)=(660165474904,660165476848) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 16800 100 (660165495835,660165497770) (twinProductBracket_16800)
  simpa only [hc] using h

theorem twinProductBracket_17000 :
    TwinProductBracket 1000000000000 17000 (660165447312,660165449268) := by
  have hc : twinRoundedRun 16900 100 (660165474904,660165476848)=(660165447312,660165449268) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 16900 100 (660165474904,660165476848) (twinProductBracket_16900)
  simpa only [hc] using h

theorem twinProductBracket_17100 :
    TwinProductBracket 1000000000000 17100 (660165422319,660165424286) := by
  have hc : twinRoundedRun 17000 100 (660165447312,660165449268)=(660165422319,660165424286) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 17000 100 (660165447312,660165449268) (twinProductBracket_17000)
  simpa only [hc] using h

theorem twinProductBracket_17200 :
    TwinProductBracket 1000000000000 17200 (660165402116,660165404092) := by
  have hc : twinRoundedRun 17100 100 (660165422319,660165424286)=(660165402116,660165404092) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 17100 100 (660165422319,660165424286) (twinProductBracket_17100)
  simpa only [hc] using h

end TwinJacobsthal
