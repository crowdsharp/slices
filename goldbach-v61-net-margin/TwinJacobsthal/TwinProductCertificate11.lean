import TwinJacobsthal.TwinProductCertificate10

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_04100 :
    TwinProductBracket 1000000000000 4100 (660179079518,660179080079) := by
  have hc : twinRoundedRun 4000 100 (660179685015,660179685561)=(660179079518,660179080079) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 4000 100 (660179685015,660179685561) (twinProductBracket_04000)
  simpa only [hc] using h

theorem twinProductBracket_04200 :
    TwinProductBracket 1000000000000 4200 (660178733129,660178733699) := by
  have hc : twinRoundedRun 4100 100 (660179079518,660179080079)=(660178733129,660178733699) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 4100 100 (660179079518,660179080079) (twinProductBracket_04100)
  simpa only [hc] using h

theorem twinProductBracket_04300 :
    TwinProductBracket 1000000000000 4300 (660178147591,660178148177) := by
  have hc : twinRoundedRun 4200 100 (660178733129,660178733699)=(660178147591,660178148177) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 4200 100 (660178733129,660178733699) (twinProductBracket_04200)
  simpa only [hc] using h

theorem twinProductBracket_04400 :
    TwinProductBracket 1000000000000 4400 (660177834748,660177835343) := by
  have hc : twinRoundedRun 4300 100 (660178147591,660178148177)=(660177834748,660177835343) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 4300 100 (660178147591,660178148177) (twinProductBracket_04300)
  simpa only [hc] using h

end TwinJacobsthal
