import TwinJacobsthal.TwinProductCertificate37

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_14900 :
    TwinProductBracket 1000000000000 14900 (660166006167,660166007909) := by
  have hc : twinRoundedRun 14800 100 (660166042072,660166043802)=(660166006167,660166007909) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 14800 100 (660166042072,660166043802) (twinProductBracket_14800)
  simpa only [hc] using h

theorem twinProductBracket_15000 :
    TwinProductBracket 1000000000000 15000 (660165982529,660165984279) := by
  have hc : twinRoundedRun 14900 100 (660166006167,660166007909)=(660165982529,660165984279) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 14900 100 (660166006167,660166007909) (twinProductBracket_14900)
  simpa only [hc] using h

theorem twinProductBracket_15100 :
    TwinProductBracket 1000000000000 15100 (660165956308,660165958067) := by
  have hc : twinRoundedRun 15000 100 (660165982529,660165984279)=(660165956308,660165958067) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 15000 100 (660165982529,660165984279) (twinProductBracket_15000)
  simpa only [hc] using h

theorem twinProductBracket_15200 :
    TwinProductBracket 1000000000000 15200 (660165921781,660165923552) := by
  have hc : twinRoundedRun 15100 100 (660165956308,660165958067)=(660165921781,660165923552) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 15100 100 (660165956308,660165958067) (twinProductBracket_15100)
  simpa only [hc] using h

end TwinJacobsthal
