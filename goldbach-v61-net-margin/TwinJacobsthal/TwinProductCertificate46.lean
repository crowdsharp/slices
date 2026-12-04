import TwinJacobsthal.TwinProductCertificate45

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_18100 :
    TwinProductBracket 1000000000000 18100 (660165202787,660165204857) := by
  have hc : twinRoundedRun 18000 100 (660165223040,660165225100)=(660165202787,660165204857) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 18000 100 (660165223040,660165225100) (twinProductBracket_18000)
  simpa only [hc] using h

theorem twinProductBracket_18200 :
    TwinProductBracket 1000000000000 18200 (660165180737,660165182818) := by
  have hc : twinRoundedRun 18100 100 (660165202787,660165204857)=(660165180737,660165182818) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 18100 100 (660165202787,660165204857) (twinProductBracket_18100)
  simpa only [hc] using h

theorem twinProductBracket_18300 :
    TwinProductBracket 1000000000000 18300 (660165158919,660165161011) := by
  have hc : twinRoundedRun 18200 100 (660165180737,660165182818)=(660165158919,660165161011) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 18200 100 (660165180737,660165182818) (twinProductBracket_18200)
  simpa only [hc] using h

theorem twinProductBracket_18400 :
    TwinProductBracket 1000000000000 18400 (660165137327,660165139430) := by
  have hc : twinRoundedRun 18300 100 (660165158919,660165161011)=(660165137327,660165139430) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 18300 100 (660165158919,660165161011) (twinProductBracket_18300)
  simpa only [hc] using h

end TwinJacobsthal
