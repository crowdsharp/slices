import TwinJacobsthal.TwinProductCertificate94

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_37700 :
    TwinProductBracket 1000000000000 37700 (660163335051,660163339040) := by
  have hc : twinRoundedRun 37600 100 (660163339711,660163343690)=(660163335051,660163339040) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 37600 100 (660163339711,660163343690) (twinProductBracket_37600)
  simpa only [hc] using h

theorem twinProductBracket_37800 :
    TwinProductBracket 1000000000000 37800 (660163332733,660163336727) := by
  have hc : twinRoundedRun 37700 100 (660163335051,660163339040)=(660163332733,660163336727) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 37700 100 (660163335051,660163339040) (twinProductBracket_37700)
  simpa only [hc] using h

theorem twinProductBracket_37900 :
    TwinProductBracket 1000000000000 37900 (660163328122,660163332126) := by
  have hc : twinRoundedRun 37800 100 (660163332733,660163336727)=(660163328122,660163332126) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 37800 100 (660163332733,660163336727) (twinProductBracket_37800)
  simpa only [hc] using h

theorem twinProductBracket_38000 :
    TwinProductBracket 1000000000000 38000 (660163323995,660163328008) := by
  have hc : twinRoundedRun 37900 100 (660163328122,660163332126)=(660163323995,660163328008) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 37900 100 (660163328122,660163332126) (twinProductBracket_37900)
  simpa only [hc] using h

end TwinJacobsthal
