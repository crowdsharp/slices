import TwinJacobsthal.TwinProductCertificate81

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_32500 :
    TwinProductBracket 1000000000000 32500 (660163607986,660163611469) := by
  have hc : twinRoundedRun 32400 100 (660163614891,660163618363)=(660163607986,660163611469) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 32400 100 (660163614891,660163618363) (twinProductBracket_32400)
  simpa only [hc] using h

theorem twinProductBracket_32600 :
    TwinProductBracket 1000000000000 32600 (660163601127,660163604621) := by
  have hc : twinRoundedRun 32500 100 (660163607986,660163611469)=(660163601127,660163604621) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 32500 100 (660163607986,660163611469) (twinProductBracket_32500)
  simpa only [hc] using h

theorem twinProductBracket_32700 :
    TwinProductBracket 1000000000000 32700 (660163595546,660163599049) := by
  have hc : twinRoundedRun 32600 100 (660163601127,660163604621)=(660163595546,660163599049) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 32600 100 (660163601127,660163604621) (twinProductBracket_32600)
  simpa only [hc] using h

theorem twinProductBracket_32800 :
    TwinProductBracket 1000000000000 32800 (660163589387,660163592900) := by
  have hc : twinRoundedRun 32700 100 (660163595546,660163599049)=(660163589387,660163592900) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 32700 100 (660163595546,660163599049) (twinProductBracket_32700)
  simpa only [hc] using h

end TwinJacobsthal
