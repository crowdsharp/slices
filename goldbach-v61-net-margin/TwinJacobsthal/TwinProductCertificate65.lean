import TwinJacobsthal.TwinProductCertificate64

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_25700 :
    TwinProductBracket 1000000000000 25700 (660164128129,660164130955) := by
  have hc : twinRoundedRun 25600 100 (660164140184,660164142998)=(660164128129,660164130955) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 25600 100 (660164140184,660164142998) (twinProductBracket_25600)
  simpa only [hc] using h

theorem twinProductBracket_25800 :
    TwinProductBracket 1000000000000 25800 (660164118168,660164121004) := by
  have hc : twinRoundedRun 25700 100 (660164128129,660164130955)=(660164118168,660164121004) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 25700 100 (660164128129,660164130955) (twinProductBracket_25700)
  simpa only [hc] using h

theorem twinProductBracket_25900 :
    TwinProductBracket 1000000000000 25900 (660164110258,660164113102) := by
  have hc : twinRoundedRun 25800 100 (660164118168,660164121004)=(660164110258,660164113102) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 25800 100 (660164118168,660164121004) (twinProductBracket_25800)
  simpa only [hc] using h

theorem twinProductBracket_26000 :
    TwinProductBracket 1000000000000 26000 (660164098487,660164101343) := by
  have hc : twinRoundedRun 25900 100 (660164110258,660164113102)=(660164098487,660164101343) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 25900 100 (660164110258,660164113102) (twinProductBracket_25900)
  simpa only [hc] using h

end TwinJacobsthal
