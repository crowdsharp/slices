import TwinJacobsthal.TwinProductCertificate56

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_22500 :
    TwinProductBracket 1000000000000 22500 (660164488774,660164491285) := by
  have hc : twinRoundedRun 22400 100 (660164499256,660164501759)=(660164488774,660164491285) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 22400 100 (660164499256,660164501759) (twinProductBracket_22400)
  simpa only [hc] using h

theorem twinProductBracket_22600 :
    TwinProductBracket 1000000000000 22600 (660164477077,660164479597) := by
  have hc : twinRoundedRun 22500 100 (660164488774,660164491285)=(660164477077,660164479597) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 22500 100 (660164488774,660164491285) (twinProductBracket_22500)
  simpa only [hc] using h

theorem twinProductBracket_22700 :
    TwinProductBracket 1000000000000 22700 (660164461634,660164464166) := by
  have hc : twinRoundedRun 22600 100 (660164477077,660164479597)=(660164461634,660164464166) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 22600 100 (660164477077,660164479597) (twinProductBracket_22600)
  simpa only [hc] using h

theorem twinProductBracket_22800 :
    TwinProductBracket 1000000000000 22800 (660164447594,660164450137) := by
  have hc : twinRoundedRun 22700 100 (660164461634,660164464166)=(660164447594,660164450137) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 22700 100 (660164461634,660164464166) (twinProductBracket_22700)
  simpa only [hc] using h

end TwinJacobsthal
