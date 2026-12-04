import TwinJacobsthal.TwinProductCertificate73

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_29300 :
    TwinProductBracket 1000000000000 29300 (660163818519,660163821698) := by
  have hc : twinRoundedRun 29200 100 (660163826245,660163829414)=(660163818519,660163821698) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 29200 100 (660163826245,660163829414) (twinProductBracket_29200)
  simpa only [hc] using h

theorem twinProductBracket_29400 :
    TwinProductBracket 1000000000000 29400 (660163810086,660163813276) := by
  have hc : twinRoundedRun 29300 100 (660163818519,660163821698)=(660163810086,660163813276) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 29300 100 (660163818519,660163821698) (twinProductBracket_29300)
  simpa only [hc] using h

theorem twinProductBracket_29500 :
    TwinProductBracket 1000000000000 29500 (660163803225,660163806424) := by
  have hc : twinRoundedRun 29400 100 (660163810086,660163813276)=(660163803225,660163806424) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 29400 100 (660163810086,660163813276) (twinProductBracket_29400)
  simpa only [hc] using h

theorem twinProductBracket_29600 :
    TwinProductBracket 1000000000000 29600 (660163795662,660163798871) := by
  have hc : twinRoundedRun 29500 100 (660163803225,660163806424)=(660163795662,660163798871) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 29500 100 (660163803225,660163806424) (twinProductBracket_29500)
  simpa only [hc] using h

end TwinJacobsthal
