import TwinJacobsthal.TwinProductCertificate87

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_34900 :
    TwinProductBracket 1000000000000 34900 (660163469287,660163473008) := by
  have hc : twinRoundedRun 34800 100 (660163474725,660163478436)=(660163469287,660163473008) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 34800 100 (660163474725,660163478436) (twinProductBracket_34800)
  simpa only [hc] using h

theorem twinProductBracket_35000 :
    TwinProductBracket 1000000000000 35000 (660163465499,660163469227) := by
  have hc : twinRoundedRun 34900 100 (660163469287,660163473008)=(660163465499,660163469227) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 34900 100 (660163469287,660163473008) (twinProductBracket_34900)
  simpa only [hc] using h

theorem twinProductBracket_35100 :
    TwinProductBracket 1000000000000 35100 (660163460123,660163463861) := by
  have hc : twinRoundedRun 35000 100 (660163465499,660163469227)=(660163460123,660163463861) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 35000 100 (660163465499,660163469227) (twinProductBracket_35000)
  simpa only [hc] using h

theorem twinProductBracket_35200 :
    TwinProductBracket 1000000000000 35200 (660163455306,660163459053) := by
  have hc : twinRoundedRun 35100 100 (660163460123,660163463861)=(660163455306,660163459053) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 35100 100 (660163460123,660163463861) (twinProductBracket_35100)
  simpa only [hc] using h

end TwinJacobsthal
