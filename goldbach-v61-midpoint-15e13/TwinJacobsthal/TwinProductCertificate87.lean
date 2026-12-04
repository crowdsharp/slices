import TwinJacobsthal.TwinProductCertificate86

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_34500 :
    TwinProductBracket 1000000000000 34500 (660163491245,660163494926) := by
  have hc : twinRoundedRun 34400 100 (660163496811,660163500482)=(660163491245,660163494926) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 34400 100 (660163496811,660163500482) (twinProductBracket_34400)
  simpa only [hc] using h

theorem twinProductBracket_34600 :
    TwinProductBracket 1000000000000 34600 (660163485706,660163489397) := by
  have hc : twinRoundedRun 34500 100 (660163491245,660163494926)=(660163485706,660163489397) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 34500 100 (660163491245,660163494926) (twinProductBracket_34500)
  simpa only [hc] using h

theorem twinProductBracket_34700 :
    TwinProductBracket 1000000000000 34700 (660163479652,660163483354) := by
  have hc : twinRoundedRun 34600 100 (660163485706,660163489397)=(660163479652,660163483354) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 34600 100 (660163485706,660163489397) (twinProductBracket_34600)
  simpa only [hc] using h

theorem twinProductBracket_34800 :
    TwinProductBracket 1000000000000 34800 (660163474725,660163478436) := by
  have hc : twinRoundedRun 34700 100 (660163479652,660163483354)=(660163474725,660163478436) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 34700 100 (660163479652,660163483354) (twinProductBracket_34700)
  simpa only [hc] using h

end TwinJacobsthal
