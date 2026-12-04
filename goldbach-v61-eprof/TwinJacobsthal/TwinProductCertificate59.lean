import TwinJacobsthal.TwinProductCertificate58

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_23300 :
    TwinProductBracket 1000000000000 23300 (660164384216,660164386810) := by
  have hc : twinRoundedRun 23200 100 (660164396433,660164399017)=(660164384216,660164386810) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 23200 100 (660164396433,660164399017) (twinProductBracket_23200)
  simpa only [hc] using h

theorem twinProductBracket_23400 :
    TwinProductBracket 1000000000000 23400 (660164373312,660164375915) := by
  have hc : twinRoundedRun 23300 100 (660164384216,660164386810)=(660164373312,660164375915) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 23300 100 (660164384216,660164386810) (twinProductBracket_23300)
  simpa only [hc] using h

theorem twinProductBracket_23500 :
    TwinProductBracket 1000000000000 23500 (660164366108,660164368717) := by
  have hc : twinRoundedRun 23400 100 (660164373312,660164375915)=(660164366108,660164368717) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 23400 100 (660164373312,660164375915) (twinProductBracket_23400)
  simpa only [hc] using h

theorem twinProductBracket_23600 :
    TwinProductBracket 1000000000000 23600 (660164351825,660164354446) := by
  have hc : twinRoundedRun 23500 100 (660164366108,660164368717)=(660164351825,660164354446) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 23500 100 (660164366108,660164368717) (twinProductBracket_23500)
  simpa only [hc] using h

end TwinJacobsthal
