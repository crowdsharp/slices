import TwinJacobsthal.TwinProductCertificate80

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_32100 :
    TwinProductBracket 1000000000000 32100 (660163634569,660163638010) := by
  have hc : twinRoundedRun 32000 100 (660163642928,660163646356)=(660163634569,660163638010) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 32000 100 (660163642928,660163646356) (twinProductBracket_32000)
  simpa only [hc] using h

theorem twinProductBracket_32200 :
    TwinProductBracket 1000000000000 32200 (660163628817,660163632267) := by
  have hc : twinRoundedRun 32100 100 (660163634569,660163638010)=(660163628817,660163632267) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 32100 100 (660163634569,660163638010) (twinProductBracket_32100)
  simpa only [hc] using h

theorem twinProductBracket_32300 :
    TwinProductBracket 1000000000000 32300 (660163623100,660163626559) := by
  have hc : twinRoundedRun 32200 100 (660163628817,660163632267)=(660163623100,660163626559) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 32200 100 (660163628817,660163632267) (twinProductBracket_32200)
  simpa only [hc] using h

theorem twinProductBracket_32400 :
    TwinProductBracket 1000000000000 32400 (660163614891,660163618363) := by
  have hc : twinRoundedRun 32300 100 (660163623100,660163626559)=(660163614891,660163618363) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 32300 100 (660163623100,660163626559) (twinProductBracket_32300)
  simpa only [hc] using h

end TwinJacobsthal
